/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_od2_s0_0 :
    pcp090_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_1 :
    pcp090_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_2 :
    pcp090_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_3 :
    pcp090_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_4 :
    pcp090_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_5 :
    pcp090_odBoxOk 2
      ⟨54, 55, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_6 :
    pcp090_odBoxOk 2
      ⟨55, 56, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_7 :
    pcp090_odBoxOk 2
      ⟨112, 113, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_8 :
    pcp090_odBoxOk 2
      ⟨113, 114, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_9 :
    pcp090_odBoxOk 2
      ⟨114, 115, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_10 :
    pcp090_odBoxOk 2
      ⟨230, 231, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_11 :
    pcp090_odBoxOk 2
      ⟨231, 232, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_12 :
    pcp090_odBoxOk 2
      ⟨232, 233, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_13 :
    pcp090_odBoxOk 2
      ⟨233, 234, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_14 :
    pcp090_odBoxOk 2
      ⟨234, 235, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_15 :
    pcp090_odBoxOk 2
      ⟨235, 236, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_16 :
    pcp090_odBoxOk 2
      ⟨236, 237, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_17 :
    pcp090_odBoxOk 2
      ⟨237, 238, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_18 :
    pcp090_odBoxOk 2
      ⟨238, 239, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_19 :
    pcp090_odBoxOk 2
      ⟨239, 240, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_20 :
    pcp090_odBoxOk 2
      ⟨480, 481, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_21 :
    pcp090_odBoxOk 2
      ⟨481, 482, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_22 :
    pcp090_odBoxOk 2
      ⟨482, 483, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_23 :
    pcp090_odBoxOk 2
      ⟨966, 967, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_24 :
    pcp090_odBoxOk 2
      ⟨967, 968, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s0_25 :
    pcp090_odBoxOk 2
      ⟨3872, 3873, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
def pcp090_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 10, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 11, 1, true⟩, ⟨54, 55, 16, 45, 12, 1, true⟩,
   ⟨55, 56, 16, 45, 13, 1, true⟩, ⟨112, 113, 32, 45, 13, 1, false⟩,
   ⟨113, 114, 32, 45, 13, 1, false⟩, ⟨114, 115, 32, 45, 14, 1, false⟩,
   ⟨230, 231, 64, 45, 12, 1, false⟩, ⟨231, 232, 64, 45, 12, 1, false⟩,
   ⟨232, 233, 64, 45, 12, 1, false⟩, ⟨233, 234, 64, 45, 12, 1, false⟩,
   ⟨234, 235, 64, 45, 13, 1, false⟩, ⟨235, 236, 64, 45, 13, 1, false⟩,
   ⟨236, 237, 64, 45, 13, 1, false⟩, ⟨237, 238, 64, 45, 13, 1, false⟩,
   ⟨238, 239, 64, 45, 14, 1, false⟩, ⟨239, 240, 64, 45, 15, 1, false⟩,
   ⟨480, 481, 128, 45, 14, 1, false⟩, ⟨481, 482, 128, 45, 14, 1, false⟩,
   ⟨482, 483, 128, 45, 15, 1, false⟩, ⟨966, 967, 256, 51, 15, 1, false⟩,
   ⟨967, 968, 256, 51, 16, 1, false⟩, ⟨3872, 3873, 1024, 51, 17, 1, false⟩]
theorem pcp090_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 2 48 1 3873 1024 24 8 pcp090_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s0_25 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od2_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 2
        24 8 3873 1024) :=
  pcp090_oddSeg 2 24 8 (by decide) 3873 1024 (by decide)
    pcp090_od2_s0_boxes rfl pcp090_od2_s0_ok

theorem pcp090_od2_s1_0 :
    pcp090_odBoxOk 2
      ⟨5841, 5843, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_1 :
    pcp090_odBoxOk 2
      ⟨5843, 5847, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_2 :
    pcp090_odBoxOk 2
      ⟨5847, 5855, 1024, 43, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_3 :
    pcp090_odBoxOk 2
      ⟨5855, 5863, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_4 :
    pcp090_odBoxOk 2
      ⟨5863, 5871, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_5 :
    pcp090_odBoxOk 2
      ⟨5871, 5879, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_6 :
    pcp090_odBoxOk 2
      ⟨5879, 5887, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_7 :
    pcp090_odBoxOk 2
      ⟨5887, 5895, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_8 :
    pcp090_odBoxOk 2
      ⟨5895, 5903, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_9 :
    pcp090_odBoxOk 2
      ⟨5903, 5911, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_10 :
    pcp090_odBoxOk 2
      ⟨5911, 5919, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_11 :
    pcp090_odBoxOk 2
      ⟨5919, 5927, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_12 :
    pcp090_odBoxOk 2
      ⟨5927, 5935, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_13 :
    pcp090_odBoxOk 2
      ⟨5935, 5943, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_14 :
    pcp090_odBoxOk 2
      ⟨5943, 5951, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_15 :
    pcp090_odBoxOk 2
      ⟨5951, 5967, 1024, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_16 :
    pcp090_odBoxOk 2
      ⟨5967, 5983, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_17 :
    pcp090_odBoxOk 2
      ⟨5983, 5999, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_18 :
    pcp090_odBoxOk 2
      ⟨5999, 6015, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_19 :
    pcp090_odBoxOk 2
      ⟨6015, 6031, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_20 :
    pcp090_odBoxOk 2
      ⟨6031, 6047, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_21 :
    pcp090_odBoxOk 2
      ⟨6047, 6063, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_22 :
    pcp090_odBoxOk 2
      ⟨6063, 6079, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_23 :
    pcp090_odBoxOk 2
      ⟨6079, 6095, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_24 :
    pcp090_odBoxOk 2
      ⟨6095, 6111, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_25 :
    pcp090_odBoxOk 2
      ⟨6111, 6127, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_26 :
    pcp090_odBoxOk 2
      ⟨6127, 6143, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_27 :
    pcp090_odBoxOk 2
      ⟨6143, 6159, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_28 :
    pcp090_odBoxOk 2
      ⟨6159, 6175, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_29 :
    pcp090_odBoxOk 2
      ⟨6175, 6191, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_30 :
    pcp090_odBoxOk 2
      ⟨6191, 6207, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_31 :
    pcp090_odBoxOk 2
      ⟨6207, 6223, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_32 :
    pcp090_odBoxOk 2
      ⟨6223, 6239, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_33 :
    pcp090_odBoxOk 2
      ⟨6239, 6255, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_34 :
    pcp090_odBoxOk 2
      ⟨6255, 6271, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_35 :
    pcp090_odBoxOk 2
      ⟨6271, 6287, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_36 :
    pcp090_odBoxOk 2
      ⟨6287, 6303, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_37 :
    pcp090_odBoxOk 2
      ⟨6303, 6319, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_38 :
    pcp090_odBoxOk 2
      ⟨6319, 6335, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_39 :
    pcp090_odBoxOk 2
      ⟨6335, 6351, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_40 :
    pcp090_odBoxOk 2
      ⟨6351, 6367, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_41 :
    pcp090_odBoxOk 2
      ⟨6367, 6383, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_42 :
    pcp090_odBoxOk 2
      ⟨6383, 6399, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_43 :
    pcp090_odBoxOk 2
      ⟨6399, 6415, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_44 :
    pcp090_odBoxOk 2
      ⟨6415, 6431, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_45 :
    pcp090_odBoxOk 2
      ⟨6431, 6447, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_46 :
    pcp090_odBoxOk 2
      ⟨6447, 6463, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_47 :
    pcp090_odBoxOk 2
      ⟨6463, 6479, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_48 :
    pcp090_odBoxOk 2
      ⟨6479, 6495, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_49 :
    pcp090_odBoxOk 2
      ⟨6495, 6511, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_50 :
    pcp090_odBoxOk 2
      ⟨6511, 6527, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_51 :
    pcp090_odBoxOk 2
      ⟨6527, 6543, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_52 :
    pcp090_odBoxOk 2
      ⟨6543, 6575, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_53 :
    pcp090_odBoxOk 2
      ⟨6575, 6607, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_54 :
    pcp090_odBoxOk 2
      ⟨6607, 6639, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_55 :
    pcp090_odBoxOk 2
      ⟨6639, 6671, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_56 :
    pcp090_odBoxOk 2
      ⟨6671, 6703, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_57 :
    pcp090_odBoxOk 2
      ⟨6703, 6735, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_58 :
    pcp090_odBoxOk 2
      ⟨6735, 6767, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_59 :
    pcp090_odBoxOk 2
      ⟨6767, 6799, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_60 :
    pcp090_odBoxOk 2
      ⟨6799, 6831, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_61 :
    pcp090_odBoxOk 2
      ⟨6831, 6863, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_62 :
    pcp090_odBoxOk 2
      ⟨6863, 6895, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_63 :
    pcp090_odBoxOk 2
      ⟨6895, 6927, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_64 :
    pcp090_odBoxOk 2
      ⟨6927, 6959, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_65 :
    pcp090_odBoxOk 2
      ⟨6959, 6991, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_66 :
    pcp090_odBoxOk 2
      ⟨6991, 7023, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_67 :
    pcp090_odBoxOk 2
      ⟨7023, 7055, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_68 :
    pcp090_odBoxOk 2
      ⟨7055, 7087, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_69 :
    pcp090_odBoxOk 2
      ⟨7087, 7119, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_70 :
    pcp090_odBoxOk 2
      ⟨7119, 7151, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_71 :
    pcp090_odBoxOk 2
      ⟨7151, 7183, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_72 :
    pcp090_odBoxOk 2
      ⟨7183, 7215, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_73 :
    pcp090_odBoxOk 2
      ⟨7215, 7247, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_74 :
    pcp090_odBoxOk 2
      ⟨7247, 7279, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_75 :
    pcp090_odBoxOk 2
      ⟨7279, 7311, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_76 :
    pcp090_odBoxOk 2
      ⟨7311, 7343, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_77 :
    pcp090_odBoxOk 2
      ⟨7343, 7375, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_78 :
    pcp090_odBoxOk 2
      ⟨7375, 7439, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_79 :
    pcp090_odBoxOk 2
      ⟨7439, 7503, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_80 :
    pcp090_odBoxOk 2
      ⟨7503, 7567, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_81 :
    pcp090_odBoxOk 2
      ⟨7567, 7631, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_82 :
    pcp090_odBoxOk 2
      ⟨7631, 7695, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_83 :
    pcp090_odBoxOk 2
      ⟨7695, 7759, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_84 :
    pcp090_odBoxOk 2
      ⟨7759, 7823, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_85 :
    pcp090_odBoxOk 2
      ⟨7823, 7887, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_86 :
    pcp090_odBoxOk 2
      ⟨7887, 7951, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_87 :
    pcp090_odBoxOk 2
      ⟨7951, 8015, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_88 :
    pcp090_odBoxOk 2
      ⟨8015, 8079, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_89 :
    pcp090_odBoxOk 2
      ⟨8079, 8143, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_90 :
    pcp090_odBoxOk 2
      ⟨8143, 8207, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_91 :
    pcp090_odBoxOk 2
      ⟨8207, 8271, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_92 :
    pcp090_odBoxOk 2
      ⟨8271, 8335, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_93 :
    pcp090_odBoxOk 2
      ⟨8335, 8399, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_94 :
    pcp090_odBoxOk 2
      ⟨8399, 8463, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_95 :
    pcp090_odBoxOk 2
      ⟨8463, 8527, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_96 :
    pcp090_odBoxOk 2
      ⟨8527, 8591, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_97 :
    pcp090_odBoxOk 2
      ⟨8591, 8655, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_98 :
    pcp090_odBoxOk 2
      ⟨8655, 8783, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_99 :
    pcp090_odBoxOk 2
      ⟨8783, 8911, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_100 :
    pcp090_odBoxOk 2
      ⟨8911, 9039, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_101 :
    pcp090_odBoxOk 2
      ⟨9039, 9167, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_102 :
    pcp090_odBoxOk 2
      ⟨9167, 9295, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_103 :
    pcp090_odBoxOk 2
      ⟨9295, 9423, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_104 :
    pcp090_odBoxOk 2
      ⟨9423, 9551, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_105 :
    pcp090_odBoxOk 2
      ⟨9551, 9679, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_106 :
    pcp090_odBoxOk 2
      ⟨9679, 9807, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_107 :
    pcp090_odBoxOk 2
      ⟨9807, 9935, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_108 :
    pcp090_odBoxOk 2
      ⟨9935, 10063, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_109 :
    pcp090_odBoxOk 2
      ⟨10063, 10191, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_110 :
    pcp090_odBoxOk 2
      ⟨10191, 10319, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_111 :
    pcp090_odBoxOk 2
      ⟨10319, 10447, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_112 :
    pcp090_odBoxOk 2
      ⟨10447, 10575, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_113 :
    pcp090_odBoxOk 2
      ⟨10575, 10703, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_114 :
    pcp090_odBoxOk 2
      ⟨10703, 10831, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_115 :
    pcp090_odBoxOk 2
      ⟨10831, 11087, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_116 :
    pcp090_odBoxOk 2
      ⟨11087, 11343, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_117 :
    pcp090_odBoxOk 2
      ⟨11343, 11599, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_118 :
    pcp090_odBoxOk 2
      ⟨11599, 11855, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_119 :
    pcp090_odBoxOk 2
      ⟨11855, 12111, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_120 :
    pcp090_odBoxOk 2
      ⟨12111, 12367, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_121 :
    pcp090_odBoxOk 2
      ⟨12367, 12623, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_122 :
    pcp090_odBoxOk 2
      ⟨12623, 12879, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_123 :
    pcp090_odBoxOk 2
      ⟨12879, 13135, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_124 :
    pcp090_odBoxOk 2
      ⟨13135, 13391, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_125 :
    pcp090_odBoxOk 2
      ⟨13391, 13647, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_126 :
    pcp090_odBoxOk 2
      ⟨13647, 13903, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_127 :
    pcp090_odBoxOk 2
      ⟨13903, 14159, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_128 :
    pcp090_odBoxOk 2
      ⟨14159, 14415, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_129 :
    pcp090_odBoxOk 2
      ⟨14415, 14671, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_130 :
    pcp090_odBoxOk 2
      ⟨14671, 14927, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_131 :
    pcp090_odBoxOk 2
      ⟨14927, 15183, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_132 :
    pcp090_odBoxOk 2
      ⟨15183, 15695, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_133 :
    pcp090_odBoxOk 2
      ⟨15695, 16207, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_134 :
    pcp090_odBoxOk 2
      ⟨16207, 16719, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_135 :
    pcp090_odBoxOk 2
      ⟨16719, 17231, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_136 :
    pcp090_odBoxOk 2
      ⟨17231, 17743, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_137 :
    pcp090_odBoxOk 2
      ⟨17743, 18255, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_138 :
    pcp090_odBoxOk 2
      ⟨18255, 18767, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_139 :
    pcp090_odBoxOk 2
      ⟨18767, 19279, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_140 :
    pcp090_odBoxOk 2
      ⟨19279, 19791, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_141 :
    pcp090_odBoxOk 2
      ⟨19791, 20303, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_142 :
    pcp090_odBoxOk 2
      ⟨20303, 20815, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_143 :
    pcp090_odBoxOk 2
      ⟨20815, 21327, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_144 :
    pcp090_odBoxOk 2
      ⟨21327, 21839, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_145 :
    pcp090_odBoxOk 2
      ⟨21839, 22351, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_146 :
    pcp090_odBoxOk 2
      ⟨22351, 22863, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_147 :
    pcp090_odBoxOk 2
      ⟨22863, 23887, 1024, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_148 :
    pcp090_odBoxOk 2
      ⟨23887, 24911, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_149 :
    pcp090_odBoxOk 2
      ⟨24911, 25935, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_150 :
    pcp090_odBoxOk 2
      ⟨25935, 26959, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_151 :
    pcp090_odBoxOk 2
      ⟨26959, 27983, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_152 :
    pcp090_odBoxOk 2
      ⟨27983, 29007, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_153 :
    pcp090_odBoxOk 2
      ⟨29007, 30031, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_154 :
    pcp090_odBoxOk 2
      ⟨30031, 31055, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_155 :
    pcp090_odBoxOk 2
      ⟨31055, 32079, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_156 :
    pcp090_odBoxOk 2
      ⟨32079, 33103, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_157 :
    pcp090_odBoxOk 2
      ⟨33103, 34127, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_158 :
    pcp090_odBoxOk 2
      ⟨34127, 35151, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_159 :
    pcp090_odBoxOk 2
      ⟨35151, 36175, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_160 :
    pcp090_odBoxOk 2
      ⟨36175, 38223, 1024, 13, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_161 :
    pcp090_odBoxOk 2
      ⟨38223, 40271, 1024, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_162 :
    pcp090_odBoxOk 2
      ⟨40271, 42319, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_163 :
    pcp090_odBoxOk 2
      ⟨42319, 44367, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_164 :
    pcp090_odBoxOk 2
      ⟨44367, 46415, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od2_s1_165 :
    pcp090_odBoxOk 2
      ⟨46415, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp090_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5841, 5843, 1024, 49, 15, 1, false⟩, ⟨5843, 5847, 1024, 49, 15, 1, false⟩,
   ⟨5847, 5855, 1024, 43, 17, 2, false⟩, ⟨5855, 5863, 1024, 43, 16, 1, false⟩,
   ⟨5863, 5871, 1024, 43, 15, 1, false⟩, ⟨5871, 5879, 1024, 43, 15, 1, false⟩,
   ⟨5879, 5887, 1024, 43, 15, 1, false⟩, ⟨5887, 5895, 1024, 43, 14, 1, false⟩,
   ⟨5895, 5903, 1024, 43, 14, 1, false⟩, ⟨5903, 5911, 1024, 43, 14, 1, false⟩,
   ⟨5911, 5919, 1024, 43, 14, 1, false⟩, ⟨5919, 5927, 1024, 43, 14, 1, false⟩,
   ⟨5927, 5935, 1024, 43, 14, 1, false⟩, ⟨5935, 5943, 1024, 43, 13, 1, false⟩,
   ⟨5943, 5951, 1024, 43, 13, 1, false⟩, ⟨5951, 5967, 1024, 43, 16, 2, false⟩,
   ⟨5967, 5983, 1024, 43, 15, 1, false⟩, ⟨5983, 5999, 1024, 43, 15, 1, false⟩,
   ⟨5999, 6015, 1024, 43, 14, 1, false⟩, ⟨6015, 6031, 1024, 43, 14, 1, false⟩,
   ⟨6031, 6047, 1024, 43, 14, 1, false⟩, ⟨6047, 6063, 1024, 43, 13, 1, false⟩,
   ⟨6063, 6079, 1024, 43, 13, 1, false⟩, ⟨6079, 6095, 1024, 43, 13, 1, false⟩,
   ⟨6095, 6111, 1024, 43, 13, 1, false⟩, ⟨6111, 6127, 1024, 43, 13, 1, false⟩,
   ⟨6127, 6143, 1024, 43, 13, 1, false⟩, ⟨6143, 6159, 1024, 43, 13, 1, false⟩,
   ⟨6159, 6175, 1024, 42, 13, 1, false⟩, ⟨6175, 6191, 1024, 42, 13, 1, false⟩,
   ⟨6191, 6207, 1024, 42, 13, 1, false⟩, ⟨6207, 6223, 1024, 42, 13, 1, false⟩,
   ⟨6223, 6239, 1024, 42, 13, 1, false⟩, ⟨6239, 6255, 1024, 42, 12, 1, false⟩,
   ⟨6255, 6271, 1024, 42, 12, 1, false⟩, ⟨6271, 6287, 1024, 42, 12, 1, false⟩,
   ⟨6287, 6303, 1024, 42, 12, 1, false⟩, ⟨6303, 6319, 1024, 42, 12, 1, false⟩,
   ⟨6319, 6335, 1024, 42, 12, 1, false⟩, ⟨6335, 6351, 1024, 42, 12, 1, false⟩,
   ⟨6351, 6367, 1024, 42, 12, 1, false⟩, ⟨6367, 6383, 1024, 42, 12, 1, false⟩,
   ⟨6383, 6399, 1024, 42, 12, 1, false⟩, ⟨6399, 6415, 1024, 42, 12, 1, false⟩,
   ⟨6415, 6431, 1024, 42, 12, 1, false⟩, ⟨6431, 6447, 1024, 42, 12, 1, false⟩,
   ⟨6447, 6463, 1024, 42, 12, 1, false⟩, ⟨6463, 6479, 1024, 42, 11, 1, false⟩,
   ⟨6479, 6495, 1024, 42, 11, 1, false⟩, ⟨6495, 6511, 1024, 42, 11, 1, false⟩,
   ⟨6511, 6527, 1024, 42, 11, 1, false⟩, ⟨6527, 6543, 1024, 42, 11, 1, false⟩,
   ⟨6543, 6575, 1024, 42, 14, 1, false⟩, ⟨6575, 6607, 1024, 42, 13, 1, false⟩,
   ⟨6607, 6639, 1024, 42, 13, 1, false⟩, ⟨6639, 6671, 1024, 42, 13, 1, false⟩,
   ⟨6671, 6703, 1024, 42, 12, 1, false⟩, ⟨6703, 6735, 1024, 42, 12, 1, false⟩,
   ⟨6735, 6767, 1024, 42, 12, 1, false⟩, ⟨6767, 6799, 1024, 42, 12, 1, false⟩]
def pcp090_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6799, 6831, 1024, 42, 11, 1, false⟩, ⟨6831, 6863, 1024, 42, 11, 1, false⟩,
   ⟨6863, 6895, 1024, 42, 11, 1, false⟩, ⟨6895, 6927, 1024, 42, 11, 1, false⟩,
   ⟨6927, 6959, 1024, 42, 11, 1, false⟩, ⟨6959, 6991, 1024, 42, 11, 1, false⟩,
   ⟨6991, 7023, 1024, 42, 11, 1, false⟩, ⟨7023, 7055, 1024, 42, 11, 1, false⟩,
   ⟨7055, 7087, 1024, 42, 11, 1, false⟩, ⟨7087, 7119, 1024, 42, 10, 1, false⟩,
   ⟨7119, 7151, 1024, 42, 10, 1, false⟩, ⟨7151, 7183, 1024, 42, 10, 1, false⟩,
   ⟨7183, 7215, 1024, 41, 10, 1, false⟩, ⟨7215, 7247, 1024, 41, 10, 1, false⟩,
   ⟨7247, 7279, 1024, 41, 10, 1, false⟩, ⟨7279, 7311, 1024, 41, 10, 1, false⟩,
   ⟨7311, 7343, 1024, 41, 10, 1, false⟩, ⟨7343, 7375, 1024, 41, 9, 1, false⟩,
   ⟨7375, 7439, 1024, 41, 13, 1, false⟩, ⟨7439, 7503, 1024, 41, 11, 1, false⟩,
   ⟨7503, 7567, 1024, 41, 11, 1, false⟩, ⟨7567, 7631, 1024, 41, 10, 1, false⟩,
   ⟨7631, 7695, 1024, 41, 10, 1, false⟩, ⟨7695, 7759, 1024, 41, 10, 1, false⟩,
   ⟨7759, 7823, 1024, 41, 9, 1, false⟩, ⟨7823, 7887, 1024, 41, 9, 1, false⟩,
   ⟨7887, 7951, 1024, 41, 9, 1, false⟩, ⟨7951, 8015, 1024, 41, 9, 1, false⟩,
   ⟨8015, 8079, 1024, 41, 9, 1, false⟩, ⟨8079, 8143, 1024, 41, 9, 1, false⟩,
   ⟨8143, 8207, 1024, 41, 9, 1, false⟩, ⟨8207, 8271, 1024, 40, 9, 1, false⟩,
   ⟨8271, 8335, 1024, 40, 8, 1, false⟩, ⟨8335, 8399, 1024, 40, 8, 1, false⟩,
   ⟨8399, 8463, 1024, 40, 8, 1, false⟩, ⟨8463, 8527, 1024, 40, 8, 1, false⟩,
   ⟨8527, 8591, 1024, 40, 8, 1, false⟩, ⟨8591, 8655, 1024, 40, 8, 1, false⟩,
   ⟨8655, 8783, 1024, 40, 10, 1, false⟩, ⟨8783, 8911, 1024, 40, 9, 1, false⟩,
   ⟨8911, 9039, 1024, 40, 9, 1, false⟩, ⟨9039, 9167, 1024, 40, 8, 1, false⟩,
   ⟨9167, 9295, 1024, 40, 8, 1, false⟩, ⟨9295, 9423, 1024, 39, 8, 1, false⟩,
   ⟨9423, 9551, 1024, 39, 8, 1, false⟩, ⟨9551, 9679, 1024, 39, 7, 1, false⟩,
   ⟨9679, 9807, 1024, 39, 7, 1, false⟩, ⟨9807, 9935, 1024, 39, 7, 1, false⟩,
   ⟨9935, 10063, 1024, 39, 7, 1, false⟩, ⟨10063, 10191, 1024, 39, 7, 1, false⟩,
   ⟨10191, 10319, 1024, 39, 7, 1, false⟩, ⟨10319, 10447, 1024, 38, 7, 1, false⟩,
   ⟨10447, 10575, 1024, 38, 7, 1, false⟩, ⟨10575, 10703, 1024, 38, 6, 1, false⟩,
   ⟨10703, 10831, 1024, 38, 6, 1, false⟩, ⟨10831, 11087, 1024, 38, 10, 1, false⟩,
   ⟨11087, 11343, 1024, 38, 8, 1, false⟩, ⟨11343, 11599, 1024, 37, 7, 1, false⟩,
   ⟨11599, 11855, 1024, 37, 7, 1, false⟩, ⟨11855, 12111, 1024, 37, 7, 1, false⟩]
def pcp090_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨12111, 12367, 1024, 37, 6, 1, false⟩, ⟨12367, 12623, 1024, 36, 6, 1, false⟩,
   ⟨12623, 12879, 1024, 36, 6, 1, false⟩, ⟨12879, 13135, 1024, 36, 6, 1, false⟩,
   ⟨13135, 13391, 1024, 36, 6, 1, false⟩, ⟨13391, 13647, 1024, 35, 5, 1, false⟩,
   ⟨13647, 13903, 1024, 35, 5, 1, false⟩, ⟨13903, 14159, 1024, 35, 5, 1, false⟩,
   ⟨14159, 14415, 1024, 35, 5, 1, false⟩, ⟨14415, 14671, 1024, 34, 5, 1, false⟩,
   ⟨14671, 14927, 1024, 34, 5, 1, false⟩, ⟨14927, 15183, 1024, 34, 5, 1, false⟩,
   ⟨15183, 15695, 1024, 34, 7, 1, false⟩, ⟨15695, 16207, 1024, 33, 6, 1, false⟩,
   ⟨16207, 16719, 1024, 33, 6, 1, false⟩, ⟨16719, 17231, 1024, 32, 6, 1, false⟩,
   ⟨17231, 17743, 1024, 32, 5, 1, false⟩, ⟨17743, 18255, 1024, 31, 5, 1, false⟩,
   ⟨18255, 18767, 1024, 31, 5, 1, false⟩, ⟨18767, 19279, 1024, 30, 5, 1, false⟩,
   ⟨19279, 19791, 1024, 30, 5, 1, false⟩, ⟨19791, 20303, 1024, 29, 5, 1, false⟩,
   ⟨20303, 20815, 1024, 29, 6, 0, false⟩, ⟨20815, 21327, 1024, 28, 5, 0, false⟩,
   ⟨21327, 21839, 1024, 28, 5, 0, false⟩, ⟨21839, 22351, 1024, 27, 5, 0, false⟩,
   ⟨22351, 22863, 1024, 27, 5, 0, false⟩, ⟨22863, 23887, 1024, 26, 7, 1, false⟩,
   ⟨23887, 24911, 1024, 25, 6, 1, false⟩, ⟨24911, 25935, 1024, 24, 7, 0, false⟩,
   ⟨25935, 26959, 1024, 23, 6, 0, false⟩, ⟨26959, 27983, 1024, 22, 5, 0, false⟩,
   ⟨27983, 29007, 1024, 21, 5, 0, false⟩, ⟨29007, 30031, 1024, 20, 5, 0, false⟩,
   ⟨30031, 31055, 1024, 19, 5, 0, false⟩, ⟨31055, 32079, 1024, 18, 5, 0, false⟩,
   ⟨32079, 33103, 1024, 17, 4, 0, false⟩, ⟨33103, 34127, 1024, 16, 4, 0, false⟩,
   ⟨34127, 35151, 1024, 15, 4, 0, false⟩, ⟨35151, 36175, 1024, 14, 4, 0, false⟩,
   ⟨36175, 38223, 1024, 13, 7, 1, false⟩, ⟨38223, 40271, 1024, 11, 6, 0, false⟩,
   ⟨40271, 42319, 1024, 9, 6, 0, false⟩, ⟨42319, 44367, 1024, 7, 5, 0, false⟩,
   ⟨44367, 46415, 1024, 5, 4, 0, false⟩, ⟨46415, 49152, 1024, 3, 3, 0, false⟩]
def pcp090_od2_s1_boxes : List OddFastBox :=
  pcp090_od2_s1_boxes_c0 ++ pcp090_od2_s1_boxes_c1 ++ pcp090_od2_s1_boxes_c2
private theorem pcp090_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 2 48 1 49152 1024
      6799 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 2 48 1 49152 1024
      5841 1024 (pcp090_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_59 <|
  hr
private theorem pcp090_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 2 48 1 49152 1024
      12111 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 2 48 1 49152 1024
      6799 1024 (pcp090_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_119 <|
  hr
private theorem pcp090_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 2 48 1 49152 1024
      12111 1024 pcp090_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od2_s1_165 <|
  checkOddSegFast_nil (by decide)
theorem pcp090_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 2 48 1 49152 1024
      5841 1024 pcp090_od2_s1_boxes = true :=
  pcp090_od2_s1_ok_s0 <|
  pcp090_od2_s1_ok_s1 <|
  pcp090_od2_s1_ok_last

theorem pcp090_od2_s1 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 2
        5841 1024 49152 1024) :=
  pcp090_oddSeg 2 5841 1024 (by decide) 49152 1024 (by decide)
    pcp090_od2_s1_boxes rfl pcp090_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
