/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_od2_s0_0 :
    pcp051_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_1 :
    pcp051_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_2 :
    pcp051_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_3 :
    pcp051_odBoxOk 2
      ⟨51, 52, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_4 :
    pcp051_odBoxOk 2
      ⟨52, 53, 16, 45, 19, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_5 :
    pcp051_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_6 :
    pcp051_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_7 :
    pcp051_odBoxOk 2
      ⟨108, 109, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_8 :
    pcp051_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_9 :
    pcp051_odBoxOk 2
      ⟨110, 111, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_10 :
    pcp051_odBoxOk 2
      ⟨111, 112, 32, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_11 :
    pcp051_odBoxOk 2
      ⟨448, 449, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_12 :
    pcp051_odBoxOk 2
      ⟨449, 450, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_13 :
    pcp051_odBoxOk 2
      ⟨450, 451, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_14 :
    pcp051_odBoxOk 2
      ⟨451, 452, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_15 :
    pcp051_odBoxOk 2
      ⟨452, 453, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_16 :
    pcp051_odBoxOk 2
      ⟨453, 454, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_17 :
    pcp051_odBoxOk 2
      ⟨454, 455, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_18 :
    pcp051_odBoxOk 2
      ⟨910, 911, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_19 :
    pcp051_odBoxOk 2
      ⟨1822, 1823, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_20 :
    pcp051_odBoxOk 2
      ⟨1823, 1824, 512, 51, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s0_21 :
    pcp051_odBoxOk 2
      ⟨3648, 3649, 1024, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp051_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨51, 52, 16, 45, 13, 1, true⟩, ⟨52, 53, 16, 45, 19, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨107, 108, 32, 45, 12, 1, true⟩, ⟨108, 109, 32, 45, 13, 1, true⟩,
   ⟨109, 110, 32, 45, 13, 1, true⟩, ⟨110, 111, 32, 45, 14, 1, true⟩,
   ⟨111, 112, 32, 45, 15, 4, true⟩, ⟨448, 449, 128, 45, 13, 1, false⟩,
   ⟨449, 450, 128, 45, 14, 1, false⟩, ⟨450, 451, 128, 45, 14, 1, false⟩,
   ⟨451, 452, 128, 45, 14, 1, false⟩, ⟨452, 453, 128, 45, 15, 1, false⟩,
   ⟨453, 454, 128, 45, 15, 1, false⟩, ⟨454, 455, 128, 45, 17, 1, false⟩,
   ⟨910, 911, 256, 51, 16, 1, false⟩, ⟨1822, 1823, 512, 51, 16, 1, false⟩,
   ⟨1823, 1824, 512, 51, 19, 1, false⟩, ⟨3648, 3649, 1024, 51, 18, 2, false⟩]
theorem pcp051_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 3649 1024 48 16 pcp051_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od2_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 2
        48 16 3649 1024) :=
  pcp051_oddSeg 2 48 16 (by decide) 3649 1024 (by decide)
    pcp051_od2_s0_boxes rfl pcp051_od2_s0_ok

theorem pcp051_od2_s1_0 :
    pcp051_odBoxOk 2
      ⟨4785, 4787, 1024, 50, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_1 :
    pcp051_odBoxOk 2
      ⟨4787, 4791, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_2 :
    pcp051_odBoxOk 2
      ⟨4791, 4799, 1024, 44, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_3 :
    pcp051_odBoxOk 2
      ⟨4799, 4807, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_4 :
    pcp051_odBoxOk 2
      ⟨4807, 4815, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_5 :
    pcp051_odBoxOk 2
      ⟨4815, 4823, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_6 :
    pcp051_odBoxOk 2
      ⟨4823, 4839, 1024, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_7 :
    pcp051_odBoxOk 2
      ⟨4839, 4855, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_8 :
    pcp051_odBoxOk 2
      ⟨4855, 4871, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_9 :
    pcp051_odBoxOk 2
      ⟨4871, 4887, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_10 :
    pcp051_odBoxOk 2
      ⟨4887, 4903, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_11 :
    pcp051_odBoxOk 2
      ⟨4903, 4919, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_12 :
    pcp051_odBoxOk 2
      ⟨4919, 4935, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_13 :
    pcp051_odBoxOk 2
      ⟨4935, 4951, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_14 :
    pcp051_odBoxOk 2
      ⟨4951, 4967, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_15 :
    pcp051_odBoxOk 2
      ⟨4967, 4983, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_16 :
    pcp051_odBoxOk 2
      ⟨4983, 4999, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_17 :
    pcp051_odBoxOk 2
      ⟨4999, 5015, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_18 :
    pcp051_odBoxOk 2
      ⟨5015, 5031, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_19 :
    pcp051_odBoxOk 2
      ⟨5031, 5063, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_20 :
    pcp051_odBoxOk 2
      ⟨5063, 5095, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_21 :
    pcp051_odBoxOk 2
      ⟨5095, 5127, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_22 :
    pcp051_odBoxOk 2
      ⟨5127, 5159, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_23 :
    pcp051_odBoxOk 2
      ⟨5159, 5191, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_24 :
    pcp051_odBoxOk 2
      ⟨5191, 5223, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_25 :
    pcp051_odBoxOk 2
      ⟨5223, 5255, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_26 :
    pcp051_odBoxOk 2
      ⟨5255, 5287, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_27 :
    pcp051_odBoxOk 2
      ⟨5287, 5319, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_28 :
    pcp051_odBoxOk 2
      ⟨5319, 5351, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_29 :
    pcp051_odBoxOk 2
      ⟨5351, 5383, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_30 :
    pcp051_odBoxOk 2
      ⟨5383, 5415, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_31 :
    pcp051_odBoxOk 2
      ⟨5415, 5447, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_32 :
    pcp051_odBoxOk 2
      ⟨5447, 5479, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_33 :
    pcp051_odBoxOk 2
      ⟨5479, 5511, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_34 :
    pcp051_odBoxOk 2
      ⟨5511, 5543, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_35 :
    pcp051_odBoxOk 2
      ⟨5543, 5575, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_36 :
    pcp051_odBoxOk 2
      ⟨5575, 5607, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_37 :
    pcp051_odBoxOk 2
      ⟨5607, 5639, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_38 :
    pcp051_odBoxOk 2
      ⟨5639, 5671, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_39 :
    pcp051_odBoxOk 2
      ⟨5671, 5703, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_40 :
    pcp051_odBoxOk 2
      ⟨5703, 5735, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_41 :
    pcp051_odBoxOk 2
      ⟨5735, 5767, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_42 :
    pcp051_odBoxOk 2
      ⟨5767, 5799, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_43 :
    pcp051_odBoxOk 2
      ⟨5799, 5831, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_44 :
    pcp051_odBoxOk 2
      ⟨5831, 5863, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_45 :
    pcp051_odBoxOk 2
      ⟨5863, 5895, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_46 :
    pcp051_odBoxOk 2
      ⟨5895, 5927, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_47 :
    pcp051_odBoxOk 2
      ⟨5927, 5959, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_48 :
    pcp051_odBoxOk 2
      ⟨5959, 5991, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_49 :
    pcp051_odBoxOk 2
      ⟨5991, 6023, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_50 :
    pcp051_odBoxOk 2
      ⟨6023, 6055, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_51 :
    pcp051_odBoxOk 2
      ⟨6055, 6087, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_52 :
    pcp051_odBoxOk 2
      ⟨6087, 6119, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_53 :
    pcp051_odBoxOk 2
      ⟨6119, 6151, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_54 :
    pcp051_odBoxOk 2
      ⟨6151, 6183, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_55 :
    pcp051_odBoxOk 2
      ⟨6183, 6215, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_56 :
    pcp051_odBoxOk 2
      ⟨6215, 6247, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_57 :
    pcp051_odBoxOk 2
      ⟨6247, 6279, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_58 :
    pcp051_odBoxOk 2
      ⟨6279, 6311, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_59 :
    pcp051_odBoxOk 2
      ⟨6311, 6343, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_60 :
    pcp051_odBoxOk 2
      ⟨6343, 6375, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_61 :
    pcp051_odBoxOk 2
      ⟨6375, 6407, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_62 :
    pcp051_odBoxOk 2
      ⟨6407, 6439, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_63 :
    pcp051_odBoxOk 2
      ⟨6439, 6471, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_64 :
    pcp051_odBoxOk 2
      ⟨6471, 6503, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_65 :
    pcp051_odBoxOk 2
      ⟨6503, 6535, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_66 :
    pcp051_odBoxOk 2
      ⟨6535, 6567, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_67 :
    pcp051_odBoxOk 2
      ⟨6567, 6599, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_68 :
    pcp051_odBoxOk 2
      ⟨6599, 6631, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_69 :
    pcp051_odBoxOk 2
      ⟨6631, 6663, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_70 :
    pcp051_odBoxOk 2
      ⟨6663, 6695, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_71 :
    pcp051_odBoxOk 2
      ⟨6695, 6727, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_72 :
    pcp051_odBoxOk 2
      ⟨6727, 6759, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_73 :
    pcp051_odBoxOk 2
      ⟨6759, 6791, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_74 :
    pcp051_odBoxOk 2
      ⟨6791, 6823, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_75 :
    pcp051_odBoxOk 2
      ⟨6823, 6855, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_76 :
    pcp051_odBoxOk 2
      ⟨6855, 6887, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_77 :
    pcp051_odBoxOk 2
      ⟨6887, 6919, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_78 :
    pcp051_odBoxOk 2
      ⟨6919, 6951, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_79 :
    pcp051_odBoxOk 2
      ⟨6951, 6983, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_80 :
    pcp051_odBoxOk 2
      ⟨6983, 7015, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_81 :
    pcp051_odBoxOk 2
      ⟨7015, 7047, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_82 :
    pcp051_odBoxOk 2
      ⟨7047, 7063, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_83 :
    pcp051_odBoxOk 2
      ⟨7063, 7079, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_84 :
    pcp051_odBoxOk 2
      ⟨7079, 7095, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_85 :
    pcp051_odBoxOk 2
      ⟨7095, 7111, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_86 :
    pcp051_odBoxOk 2
      ⟨7111, 7127, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_87 :
    pcp051_odBoxOk 2
      ⟨7127, 7143, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_88 :
    pcp051_odBoxOk 2
      ⟨7143, 7159, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_89 :
    pcp051_odBoxOk 2
      ⟨7159, 7175, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_90 :
    pcp051_odBoxOk 2
      ⟨7175, 7191, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_91 :
    pcp051_odBoxOk 2
      ⟨7191, 7207, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_92 :
    pcp051_odBoxOk 2
      ⟨7207, 7223, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_93 :
    pcp051_odBoxOk 2
      ⟨7223, 7239, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_94 :
    pcp051_odBoxOk 2
      ⟨7239, 7255, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_95 :
    pcp051_odBoxOk 2
      ⟨7255, 7287, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_96 :
    pcp051_odBoxOk 2
      ⟨7287, 7319, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_97 :
    pcp051_odBoxOk 2
      ⟨7319, 7351, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_98 :
    pcp051_odBoxOk 2
      ⟨7351, 7383, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_99 :
    pcp051_odBoxOk 2
      ⟨7383, 7415, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_100 :
    pcp051_odBoxOk 2
      ⟨7415, 7447, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_101 :
    pcp051_odBoxOk 2
      ⟨7447, 7479, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_102 :
    pcp051_odBoxOk 2
      ⟨7479, 7511, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_103 :
    pcp051_odBoxOk 2
      ⟨7511, 7543, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_104 :
    pcp051_odBoxOk 2
      ⟨7543, 7575, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_105 :
    pcp051_odBoxOk 2
      ⟨7575, 7607, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_106 :
    pcp051_odBoxOk 2
      ⟨7607, 7639, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_107 :
    pcp051_odBoxOk 2
      ⟨7639, 7671, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_108 :
    pcp051_odBoxOk 2
      ⟨7671, 7703, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_109 :
    pcp051_odBoxOk 2
      ⟨7703, 7735, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_110 :
    pcp051_odBoxOk 2
      ⟨7735, 7767, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_111 :
    pcp051_odBoxOk 2
      ⟨7767, 7799, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_112 :
    pcp051_odBoxOk 2
      ⟨7799, 7863, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_113 :
    pcp051_odBoxOk 2
      ⟨7863, 7927, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_114 :
    pcp051_odBoxOk 2
      ⟨7927, 7991, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_115 :
    pcp051_odBoxOk 2
      ⟨7991, 8055, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_116 :
    pcp051_odBoxOk 2
      ⟨8055, 8119, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_117 :
    pcp051_odBoxOk 2
      ⟨8119, 8183, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_118 :
    pcp051_odBoxOk 2
      ⟨8183, 8247, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_119 :
    pcp051_odBoxOk 2
      ⟨8247, 8311, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_120 :
    pcp051_odBoxOk 2
      ⟨8311, 8375, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_121 :
    pcp051_odBoxOk 2
      ⟨8375, 8439, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_122 :
    pcp051_odBoxOk 2
      ⟨8439, 8503, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_123 :
    pcp051_odBoxOk 2
      ⟨8503, 8567, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_124 :
    pcp051_odBoxOk 2
      ⟨8567, 8631, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_125 :
    pcp051_odBoxOk 2
      ⟨8631, 8695, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_126 :
    pcp051_odBoxOk 2
      ⟨8695, 8823, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_127 :
    pcp051_odBoxOk 2
      ⟨8823, 8951, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_128 :
    pcp051_odBoxOk 2
      ⟨8951, 9079, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_129 :
    pcp051_odBoxOk 2
      ⟨9079, 9207, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_130 :
    pcp051_odBoxOk 2
      ⟨9207, 9335, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_131 :
    pcp051_odBoxOk 2
      ⟨9335, 9463, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_132 :
    pcp051_odBoxOk 2
      ⟨9463, 9591, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_133 :
    pcp051_odBoxOk 2
      ⟨9591, 9719, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_134 :
    pcp051_odBoxOk 2
      ⟨9719, 9847, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_135 :
    pcp051_odBoxOk 2
      ⟨9847, 9975, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_136 :
    pcp051_odBoxOk 2
      ⟨9975, 10103, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_137 :
    pcp051_odBoxOk 2
      ⟨10103, 10231, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_138 :
    pcp051_odBoxOk 2
      ⟨10231, 10359, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_139 :
    pcp051_odBoxOk 2
      ⟨10359, 10615, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_140 :
    pcp051_odBoxOk 2
      ⟨10615, 10871, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_141 :
    pcp051_odBoxOk 2
      ⟨10871, 11127, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_142 :
    pcp051_odBoxOk 2
      ⟨11127, 11383, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_143 :
    pcp051_odBoxOk 2
      ⟨11383, 11639, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_144 :
    pcp051_odBoxOk 2
      ⟨11639, 11895, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_145 :
    pcp051_odBoxOk 2
      ⟨11895, 12151, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_146 :
    pcp051_odBoxOk 2
      ⟨12151, 12407, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_147 :
    pcp051_odBoxOk 2
      ⟨12407, 12663, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_148 :
    pcp051_odBoxOk 2
      ⟨12663, 12919, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_149 :
    pcp051_odBoxOk 2
      ⟨12919, 13175, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_150 :
    pcp051_odBoxOk 2
      ⟨13175, 13431, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_151 :
    pcp051_odBoxOk 2
      ⟨13431, 13943, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_152 :
    pcp051_odBoxOk 2
      ⟨13943, 14455, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_153 :
    pcp051_odBoxOk 2
      ⟨14455, 14967, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_154 :
    pcp051_odBoxOk 2
      ⟨14967, 15479, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_155 :
    pcp051_odBoxOk 2
      ⟨15479, 15991, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_156 :
    pcp051_odBoxOk 2
      ⟨15991, 16503, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_157 :
    pcp051_odBoxOk 2
      ⟨16503, 17015, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_158 :
    pcp051_odBoxOk 2
      ⟨17015, 17527, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_159 :
    pcp051_odBoxOk 2
      ⟨17527, 18039, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_160 :
    pcp051_odBoxOk 2
      ⟨18039, 18551, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_161 :
    pcp051_odBoxOk 2
      ⟨18551, 19575, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_162 :
    pcp051_odBoxOk 2
      ⟨19575, 20599, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_163 :
    pcp051_odBoxOk 2
      ⟨20599, 21623, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_164 :
    pcp051_odBoxOk 2
      ⟨21623, 22647, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_165 :
    pcp051_odBoxOk 2
      ⟨22647, 23671, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_166 :
    pcp051_odBoxOk 2
      ⟨23671, 24695, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_167 :
    pcp051_odBoxOk 2
      ⟨24695, 25719, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_168 :
    pcp051_odBoxOk 2
      ⟨25719, 26743, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_169 :
    pcp051_odBoxOk 2
      ⟨26743, 27767, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_170 :
    pcp051_odBoxOk 2
      ⟨27767, 28791, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_171 :
    pcp051_odBoxOk 2
      ⟨28791, 30839, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_172 :
    pcp051_odBoxOk 2
      ⟨30839, 32887, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_173 :
    pcp051_odBoxOk 2
      ⟨32887, 34935, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_174 :
    pcp051_odBoxOk 2
      ⟨34935, 36983, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_175 :
    pcp051_odBoxOk 2
      ⟨36983, 39031, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_176 :
    pcp051_odBoxOk 2
      ⟨39031, 41079, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_177 :
    pcp051_odBoxOk 2
      ⟨41079, 43127, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_178 :
    pcp051_odBoxOk 2
      ⟨43127, 45175, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_179 :
    pcp051_odBoxOk 2
      ⟨90350, 94327, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od2_s1_180 :
    pcp051_odBoxOk 2
      ⟨94327, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp051_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4785, 4787, 1024, 50, 18, 2, false⟩, ⟨4787, 4791, 1024, 50, 17, 2, false⟩,
   ⟨4791, 4799, 1024, 44, 17, 2, false⟩, ⟨4799, 4807, 1024, 44, 15, 1, false⟩,
   ⟨4807, 4815, 1024, 44, 15, 1, false⟩, ⟨4815, 4823, 1024, 44, 14, 1, false⟩,
   ⟨4823, 4839, 1024, 44, 16, 2, false⟩, ⟨4839, 4855, 1024, 44, 15, 1, false⟩,
   ⟨4855, 4871, 1024, 44, 14, 1, false⟩, ⟨4871, 4887, 1024, 44, 14, 1, false⟩,
   ⟨4887, 4903, 1024, 44, 13, 1, false⟩, ⟨4903, 4919, 1024, 44, 13, 1, false⟩,
   ⟨4919, 4935, 1024, 44, 13, 1, false⟩, ⟨4935, 4951, 1024, 44, 13, 1, false⟩,
   ⟨4951, 4967, 1024, 44, 13, 1, false⟩, ⟨4967, 4983, 1024, 44, 13, 1, false⟩,
   ⟨4983, 4999, 1024, 44, 12, 1, false⟩, ⟨4999, 5015, 1024, 44, 12, 1, false⟩,
   ⟨5015, 5031, 1024, 44, 12, 1, false⟩, ⟨5031, 5063, 1024, 44, 15, 1, false⟩,
   ⟨5063, 5095, 1024, 44, 14, 1, false⟩, ⟨5095, 5127, 1024, 44, 13, 1, false⟩,
   ⟨5127, 5159, 1024, 43, 13, 1, false⟩, ⟨5159, 5191, 1024, 43, 13, 1, false⟩,
   ⟨5191, 5223, 1024, 43, 12, 1, false⟩, ⟨5223, 5255, 1024, 43, 12, 1, false⟩,
   ⟨5255, 5287, 1024, 43, 12, 1, false⟩, ⟨5287, 5319, 1024, 43, 12, 1, false⟩,
   ⟨5319, 5351, 1024, 43, 12, 1, false⟩, ⟨5351, 5383, 1024, 43, 11, 1, false⟩,
   ⟨5383, 5415, 1024, 43, 11, 1, false⟩, ⟨5415, 5447, 1024, 43, 11, 1, false⟩,
   ⟨5447, 5479, 1024, 43, 11, 1, false⟩, ⟨5479, 5511, 1024, 43, 11, 1, false⟩,
   ⟨5511, 5543, 1024, 43, 11, 1, false⟩, ⟨5543, 5575, 1024, 43, 11, 1, false⟩,
   ⟨5575, 5607, 1024, 43, 11, 1, false⟩, ⟨5607, 5639, 1024, 43, 11, 1, false⟩,
   ⟨5639, 5671, 1024, 43, 11, 1, false⟩, ⟨5671, 5703, 1024, 43, 11, 1, false⟩,
   ⟨5703, 5735, 1024, 43, 11, 1, false⟩, ⟨5735, 5767, 1024, 43, 11, 1, false⟩,
   ⟨5767, 5799, 1024, 43, 11, 1, false⟩, ⟨5799, 5831, 1024, 43, 11, 1, false⟩,
   ⟨5831, 5863, 1024, 43, 11, 1, false⟩, ⟨5863, 5895, 1024, 43, 11, 1, false⟩,
   ⟨5895, 5927, 1024, 43, 11, 1, false⟩, ⟨5927, 5959, 1024, 43, 11, 1, false⟩,
   ⟨5959, 5991, 1024, 43, 11, 1, false⟩, ⟨5991, 6023, 1024, 43, 11, 1, false⟩,
   ⟨6023, 6055, 1024, 43, 11, 1, false⟩, ⟨6055, 6087, 1024, 43, 11, 1, false⟩,
   ⟨6087, 6119, 1024, 43, 11, 1, false⟩, ⟨6119, 6151, 1024, 43, 11, 1, false⟩,
   ⟨6151, 6183, 1024, 42, 11, 1, false⟩, ⟨6183, 6215, 1024, 42, 11, 1, false⟩,
   ⟨6215, 6247, 1024, 42, 11, 1, false⟩, ⟨6247, 6279, 1024, 42, 11, 1, false⟩,
   ⟨6279, 6311, 1024, 42, 11, 1, false⟩, ⟨6311, 6343, 1024, 42, 11, 1, false⟩]
def pcp051_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6343, 6375, 1024, 42, 11, 1, false⟩, ⟨6375, 6407, 1024, 42, 11, 1, false⟩,
   ⟨6407, 6439, 1024, 42, 11, 1, false⟩, ⟨6439, 6471, 1024, 42, 11, 1, false⟩,
   ⟨6471, 6503, 1024, 42, 11, 1, false⟩, ⟨6503, 6535, 1024, 42, 11, 1, false⟩,
   ⟨6535, 6567, 1024, 42, 11, 1, false⟩, ⟨6567, 6599, 1024, 42, 11, 1, false⟩,
   ⟨6599, 6631, 1024, 42, 11, 1, false⟩, ⟨6631, 6663, 1024, 42, 11, 1, false⟩,
   ⟨6663, 6695, 1024, 42, 11, 1, false⟩, ⟨6695, 6727, 1024, 42, 11, 1, false⟩,
   ⟨6727, 6759, 1024, 42, 11, 1, false⟩, ⟨6759, 6791, 1024, 42, 11, 1, false⟩,
   ⟨6791, 6823, 1024, 42, 12, 1, false⟩, ⟨6823, 6855, 1024, 42, 12, 1, false⟩,
   ⟨6855, 6887, 1024, 42, 12, 1, false⟩, ⟨6887, 6919, 1024, 42, 12, 1, false⟩,
   ⟨6919, 6951, 1024, 42, 13, 1, false⟩, ⟨6951, 6983, 1024, 42, 13, 1, false⟩,
   ⟨6983, 7015, 1024, 42, 13, 1, false⟩, ⟨7015, 7047, 1024, 42, 15, 1, false⟩,
   ⟨7047, 7063, 1024, 42, 11, 1, false⟩, ⟨7063, 7079, 1024, 42, 11, 1, false⟩,
   ⟨7079, 7095, 1024, 42, 11, 1, false⟩, ⟨7095, 7111, 1024, 42, 11, 1, false⟩,
   ⟨7111, 7127, 1024, 42, 11, 1, false⟩, ⟨7127, 7143, 1024, 42, 11, 1, false⟩,
   ⟨7143, 7159, 1024, 42, 11, 1, false⟩, ⟨7159, 7175, 1024, 42, 11, 1, false⟩,
   ⟨7175, 7191, 1024, 41, 11, 1, false⟩, ⟨7191, 7207, 1024, 41, 11, 1, false⟩,
   ⟨7207, 7223, 1024, 41, 11, 1, false⟩, ⟨7223, 7239, 1024, 41, 11, 1, false⟩,
   ⟨7239, 7255, 1024, 41, 11, 1, false⟩, ⟨7255, 7287, 1024, 41, 15, 1, false⟩,
   ⟨7287, 7319, 1024, 41, 13, 1, false⟩, ⟨7319, 7351, 1024, 41, 13, 1, false⟩,
   ⟨7351, 7383, 1024, 41, 12, 1, false⟩, ⟨7383, 7415, 1024, 41, 12, 1, false⟩,
   ⟨7415, 7447, 1024, 41, 11, 1, false⟩, ⟨7447, 7479, 1024, 41, 11, 1, false⟩,
   ⟨7479, 7511, 1024, 41, 11, 1, false⟩, ⟨7511, 7543, 1024, 41, 11, 1, false⟩,
   ⟨7543, 7575, 1024, 41, 11, 1, false⟩, ⟨7575, 7607, 1024, 41, 10, 1, false⟩,
   ⟨7607, 7639, 1024, 41, 10, 1, false⟩, ⟨7639, 7671, 1024, 41, 10, 1, false⟩,
   ⟨7671, 7703, 1024, 41, 10, 1, false⟩, ⟨7703, 7735, 1024, 41, 10, 1, false⟩,
   ⟨7735, 7767, 1024, 41, 9, 1, false⟩, ⟨7767, 7799, 1024, 41, 9, 1, false⟩,
   ⟨7799, 7863, 1024, 41, 12, 1, false⟩, ⟨7863, 7927, 1024, 41, 11, 1, false⟩,
   ⟨7927, 7991, 1024, 41, 10, 1, false⟩, ⟨7991, 8055, 1024, 41, 10, 1, false⟩,
   ⟨8055, 8119, 1024, 41, 9, 1, false⟩, ⟨8119, 8183, 1024, 41, 9, 1, false⟩,
   ⟨8183, 8247, 1024, 41, 9, 1, false⟩, ⟨8247, 8311, 1024, 40, 9, 1, false⟩]
def pcp051_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨8311, 8375, 1024, 40, 9, 1, false⟩, ⟨8375, 8439, 1024, 40, 9, 1, false⟩,
   ⟨8439, 8503, 1024, 40, 8, 1, false⟩, ⟨8503, 8567, 1024, 40, 8, 1, false⟩,
   ⟨8567, 8631, 1024, 40, 8, 1, false⟩, ⟨8631, 8695, 1024, 40, 8, 1, false⟩,
   ⟨8695, 8823, 1024, 40, 10, 1, false⟩, ⟨8823, 8951, 1024, 40, 9, 1, false⟩,
   ⟨8951, 9079, 1024, 40, 9, 1, false⟩, ⟨9079, 9207, 1024, 40, 8, 1, false⟩,
   ⟨9207, 9335, 1024, 40, 8, 1, false⟩, ⟨9335, 9463, 1024, 39, 7, 1, false⟩,
   ⟨9463, 9591, 1024, 39, 7, 1, false⟩, ⟨9591, 9719, 1024, 39, 7, 1, false⟩,
   ⟨9719, 9847, 1024, 39, 7, 1, false⟩, ⟨9847, 9975, 1024, 39, 7, 1, false⟩,
   ⟨9975, 10103, 1024, 39, 7, 1, false⟩, ⟨10103, 10231, 1024, 39, 7, 1, false⟩,
   ⟨10231, 10359, 1024, 39, 6, 1, false⟩, ⟨10359, 10615, 1024, 38, 9, 1, false⟩,
   ⟨10615, 10871, 1024, 38, 7, 1, false⟩, ⟨10871, 11127, 1024, 38, 7, 1, false⟩,
   ⟨11127, 11383, 1024, 38, 7, 1, false⟩, ⟨11383, 11639, 1024, 37, 6, 1, false⟩,
   ⟨11639, 11895, 1024, 37, 6, 1, false⟩, ⟨11895, 12151, 1024, 37, 6, 1, false⟩,
   ⟨12151, 12407, 1024, 37, 5, 1, false⟩, ⟨12407, 12663, 1024, 36, 5, 1, false⟩,
   ⟨12663, 12919, 1024, 36, 5, 1, false⟩, ⟨12919, 13175, 1024, 36, 5, 1, false⟩,
   ⟨13175, 13431, 1024, 36, 5, 1, false⟩, ⟨13431, 13943, 1024, 35, 7, 1, false⟩,
   ⟨13943, 14455, 1024, 35, 7, 1, false⟩, ⟨14455, 14967, 1024, 34, 6, 1, false⟩,
   ⟨14967, 15479, 1024, 34, 5, 1, false⟩, ⟨15479, 15991, 1024, 33, 5, 1, false⟩,
   ⟨15991, 16503, 1024, 33, 5, 1, false⟩, ⟨16503, 17015, 1024, 32, 5, 1, false⟩,
   ⟨17015, 17527, 1024, 32, 5, 1, false⟩, ⟨17527, 18039, 1024, 31, 5, 1, false⟩,
   ⟨18039, 18551, 1024, 31, 5, 1, false⟩, ⟨18551, 19575, 1024, 30, 7, 1, false⟩,
   ⟨19575, 20599, 1024, 29, 6, 1, false⟩, ⟨20599, 21623, 1024, 28, 5, 1, false⟩,
   ⟨21623, 22647, 1024, 27, 6, 0, false⟩, ⟨22647, 23671, 1024, 26, 5, 0, false⟩,
   ⟨23671, 24695, 1024, 25, 5, 0, false⟩, ⟨24695, 25719, 1024, 24, 5, 0, false⟩,
   ⟨25719, 26743, 1024, 23, 5, 0, false⟩, ⟨26743, 27767, 1024, 22, 4, 0, false⟩,
   ⟨27767, 28791, 1024, 21, 4, 0, false⟩, ⟨28791, 30839, 1024, 20, 6, 1, false⟩,
   ⟨30839, 32887, 1024, 18, 6, 0, false⟩, ⟨32887, 34935, 1024, 16, 5, 0, false⟩,
   ⟨34935, 36983, 1024, 14, 5, 0, false⟩, ⟨36983, 39031, 1024, 12, 5, 0, false⟩,
   ⟨39031, 41079, 1024, 10, 5, 0, false⟩, ⟨41079, 43127, 1024, 8, 4, 0, false⟩,
   ⟨43127, 45175, 1024, 6, 4, 0, false⟩, ⟨90350, 94327, 2048, 4, 4, 0, false⟩]
def pcp051_od2_s1_boxes_c3 : List OddFastBox :=
  [⟨94327, 98304, 2048, 2, 2, 0, false⟩]
def pcp051_od2_s1_boxes : List OddFastBox :=
  pcp051_od2_s1_boxes_c0 ++ pcp051_od2_s1_boxes_c1 ++ pcp051_od2_s1_boxes_c2 ++
  pcp051_od2_s1_boxes_c3
private theorem pcp051_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      6343 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      4785 1024 (pcp051_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_59 <|
  hr
private theorem pcp051_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      8311 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      6343 1024 (pcp051_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_119 <|
  hr
private theorem pcp051_od2_s1_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      94327 2048 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      8311 1024 (pcp051_od2_s1_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_179 <|
  hr
private theorem pcp051_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      94327 2048 pcp051_od2_s1_boxes_c3 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od2_s1_180 <|
  checkOddSegFast_nil (by decide)
theorem pcp051_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 2 48 1 98304 2048
      4785 1024 pcp051_od2_s1_boxes = true :=
  pcp051_od2_s1_ok_s0 <|
  pcp051_od2_s1_ok_s1 <|
  pcp051_od2_s1_ok_s2 <|
  pcp051_od2_s1_ok_last

theorem pcp051_od2_s1 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 2
        4785 1024 98304 2048) :=
  pcp051_oddSeg 2 4785 1024 (by decide) 98304 2048 (by decide)
    pcp051_od2_s1_boxes rfl pcp051_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
