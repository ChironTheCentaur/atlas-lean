/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP000Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[174/125,5577/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp000_od2_s0_0 :
    pcp000_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_1 :
    pcp000_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_2 :
    pcp000_odBoxOk 2
      ⟨51, 52, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_3 :
    pcp000_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_4 :
    pcp000_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_5 :
    pcp000_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_6 :
    pcp000_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_7 :
    pcp000_odBoxOk 2
      ⟨112, 113, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_8 :
    pcp000_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_9 :
    pcp000_odBoxOk 2
      ⟨114, 115, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_10 :
    pcp000_odBoxOk 2
      ⟨115, 116, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_11 :
    pcp000_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_12 :
    pcp000_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_13 :
    pcp000_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_14 :
    pcp000_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_15 :
    pcp000_odBoxOk 2
      ⟨238, 239, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_16 :
    pcp000_odBoxOk 2
      ⟨239, 240, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_17 :
    pcp000_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_18 :
    pcp000_odBoxOk 2
      ⟨241, 242, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_19 :
    pcp000_odBoxOk 2
      ⟨242, 243, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_20 :
    pcp000_odBoxOk 2
      ⟨243, 244, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_21 :
    pcp000_odBoxOk 2
      ⟨244, 245, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_22 :
    pcp000_odBoxOk 2
      ⟨245, 246, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_23 :
    pcp000_odBoxOk 2
      ⟨246, 247, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_24 :
    pcp000_odBoxOk 2
      ⟨247, 248, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_25 :
    pcp000_odBoxOk 2
      ⟨496, 497, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_26 :
    pcp000_odBoxOk 2
      ⟨497, 498, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_27 :
    pcp000_odBoxOk 2
      ⟨498, 499, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_28 :
    pcp000_odBoxOk 2
      ⟨499, 500, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_29 :
    pcp000_odBoxOk 2
      ⟨1000, 1001, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s0_30 :
    pcp000_odBoxOk 2
      ⟨4004, 4005, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
def pcp000_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 10, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 11, 1, true⟩, ⟨54, 55, 16, 45, 11, 1, true⟩,
   ⟨55, 56, 16, 45, 12, 1, true⟩, ⟨112, 113, 32, 45, 12, 1, false⟩,
   ⟨113, 114, 32, 45, 12, 1, false⟩, ⟨114, 115, 32, 45, 13, 1, false⟩,
   ⟨115, 116, 32, 45, 13, 1, false⟩, ⟨116, 117, 32, 45, 13, 1, false⟩,
   ⟨117, 118, 32, 45, 14, 1, false⟩, ⟨236, 237, 64, 45, 12, 1, false⟩,
   ⟨237, 238, 64, 45, 12, 1, false⟩, ⟨238, 239, 64, 45, 12, 1, false⟩,
   ⟨239, 240, 64, 45, 12, 1, false⟩, ⟨240, 241, 64, 45, 13, 1, false⟩,
   ⟨241, 242, 64, 45, 13, 1, false⟩, ⟨242, 243, 64, 45, 13, 1, false⟩,
   ⟨243, 244, 64, 45, 13, 1, false⟩, ⟨244, 245, 64, 45, 13, 1, false⟩,
   ⟨245, 246, 64, 45, 14, 1, false⟩, ⟨246, 247, 64, 45, 15, 1, false⟩,
   ⟨247, 248, 64, 45, 15, 1, false⟩, ⟨496, 497, 128, 45, 14, 1, false⟩,
   ⟨497, 498, 128, 45, 15, 1, false⟩, ⟨498, 499, 128, 45, 15, 1, false⟩,
   ⟨499, 500, 128, 45, 17, 1, false⟩, ⟨1000, 1001, 256, 51, 17, 1, false⟩,
   ⟨4004, 4005, 1024, 51, 17, 1, false⟩]
theorem pcp000_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 4005 1024 24 8 pcp000_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s0_30 <|
  checkOddSegFast_nil (by decide)

theorem pcp000_od2_s0 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 2
        24 8 4005 1024) :=
  pcp000_oddSeg 2 24 8 (by decide) 4005 1024 (by decide)
    pcp000_od2_s0_boxes rfl pcp000_od2_s0_ok

theorem pcp000_od2_s1_0 :
    pcp000_odBoxOk 2
      ⟨5909, 5911, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_1 :
    pcp000_odBoxOk 2
      ⟨5911, 5915, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_2 :
    pcp000_odBoxOk 2
      ⟨5915, 5919, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_3 :
    pcp000_odBoxOk 2
      ⟨5919, 5923, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_4 :
    pcp000_odBoxOk 2
      ⟨5923, 5927, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_5 :
    pcp000_odBoxOk 2
      ⟨5927, 5935, 1024, 43, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_6 :
    pcp000_odBoxOk 2
      ⟨5935, 5943, 1024, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_7 :
    pcp000_odBoxOk 2
      ⟨5943, 5951, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_8 :
    pcp000_odBoxOk 2
      ⟨5951, 5959, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_9 :
    pcp000_odBoxOk 2
      ⟨5959, 5967, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_10 :
    pcp000_odBoxOk 2
      ⟨5967, 5975, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_11 :
    pcp000_odBoxOk 2
      ⟨5975, 5983, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_12 :
    pcp000_odBoxOk 2
      ⟨5983, 5991, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_13 :
    pcp000_odBoxOk 2
      ⟨5991, 5999, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_14 :
    pcp000_odBoxOk 2
      ⟨5999, 6007, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_15 :
    pcp000_odBoxOk 2
      ⟨6007, 6015, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_16 :
    pcp000_odBoxOk 2
      ⟨6015, 6023, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_17 :
    pcp000_odBoxOk 2
      ⟨6023, 6031, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_18 :
    pcp000_odBoxOk 2
      ⟨6031, 6039, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_19 :
    pcp000_odBoxOk 2
      ⟨6039, 6047, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_20 :
    pcp000_odBoxOk 2
      ⟨6047, 6055, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_21 :
    pcp000_odBoxOk 2
      ⟨6055, 6063, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_22 :
    pcp000_odBoxOk 2
      ⟨6063, 6071, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_23 :
    pcp000_odBoxOk 2
      ⟨6071, 6079, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_24 :
    pcp000_odBoxOk 2
      ⟨6079, 6087, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_25 :
    pcp000_odBoxOk 2
      ⟨6087, 6095, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_26 :
    pcp000_odBoxOk 2
      ⟨6095, 6103, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_27 :
    pcp000_odBoxOk 2
      ⟨6103, 6111, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_28 :
    pcp000_odBoxOk 2
      ⟨6111, 6119, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_29 :
    pcp000_odBoxOk 2
      ⟨6119, 6127, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_30 :
    pcp000_odBoxOk 2
      ⟨6127, 6143, 1024, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_31 :
    pcp000_odBoxOk 2
      ⟨6143, 6159, 1024, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_32 :
    pcp000_odBoxOk 2
      ⟨6159, 6175, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_33 :
    pcp000_odBoxOk 2
      ⟨6175, 6191, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_34 :
    pcp000_odBoxOk 2
      ⟨6191, 6207, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_35 :
    pcp000_odBoxOk 2
      ⟨6207, 6223, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_36 :
    pcp000_odBoxOk 2
      ⟨6223, 6239, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_37 :
    pcp000_odBoxOk 2
      ⟨6239, 6255, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_38 :
    pcp000_odBoxOk 2
      ⟨6255, 6271, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_39 :
    pcp000_odBoxOk 2
      ⟨6271, 6287, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_40 :
    pcp000_odBoxOk 2
      ⟨6287, 6303, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_41 :
    pcp000_odBoxOk 2
      ⟨6303, 6319, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_42 :
    pcp000_odBoxOk 2
      ⟨6319, 6335, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_43 :
    pcp000_odBoxOk 2
      ⟨6335, 6351, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_44 :
    pcp000_odBoxOk 2
      ⟨6351, 6367, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_45 :
    pcp000_odBoxOk 2
      ⟨6367, 6383, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_46 :
    pcp000_odBoxOk 2
      ⟨6383, 6399, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_47 :
    pcp000_odBoxOk 2
      ⟨6399, 6415, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_48 :
    pcp000_odBoxOk 2
      ⟨6415, 6431, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_49 :
    pcp000_odBoxOk 2
      ⟨6431, 6447, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_50 :
    pcp000_odBoxOk 2
      ⟨6447, 6463, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_51 :
    pcp000_odBoxOk 2
      ⟨6463, 6471, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_52 :
    pcp000_odBoxOk 2
      ⟨6471, 6479, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_53 :
    pcp000_odBoxOk 2
      ⟨6479, 6487, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_54 :
    pcp000_odBoxOk 2
      ⟨6487, 6495, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_55 :
    pcp000_odBoxOk 2
      ⟨6495, 6503, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_56 :
    pcp000_odBoxOk 2
      ⟨6503, 6511, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_57 :
    pcp000_odBoxOk 2
      ⟨6511, 6519, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_58 :
    pcp000_odBoxOk 2
      ⟨6519, 6527, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_59 :
    pcp000_odBoxOk 2
      ⟨6527, 6535, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_60 :
    pcp000_odBoxOk 2
      ⟨6535, 6543, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_61 :
    pcp000_odBoxOk 2
      ⟨6543, 6551, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_62 :
    pcp000_odBoxOk 2
      ⟨6551, 6559, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_63 :
    pcp000_odBoxOk 2
      ⟨6559, 6567, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_64 :
    pcp000_odBoxOk 2
      ⟨6567, 6575, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_65 :
    pcp000_odBoxOk 2
      ⟨6575, 6583, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_66 :
    pcp000_odBoxOk 2
      ⟨6583, 6591, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_67 :
    pcp000_odBoxOk 2
      ⟨6591, 6599, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_68 :
    pcp000_odBoxOk 2
      ⟨6599, 6607, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_69 :
    pcp000_odBoxOk 2
      ⟨6607, 6615, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_70 :
    pcp000_odBoxOk 2
      ⟨6615, 6623, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_71 :
    pcp000_odBoxOk 2
      ⟨6623, 6631, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_72 :
    pcp000_odBoxOk 2
      ⟨6631, 6639, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_73 :
    pcp000_odBoxOk 2
      ⟨6639, 6647, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_74 :
    pcp000_odBoxOk 2
      ⟨6647, 6655, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_75 :
    pcp000_odBoxOk 2
      ⟨6655, 6663, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_76 :
    pcp000_odBoxOk 2
      ⟨6663, 6671, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_77 :
    pcp000_odBoxOk 2
      ⟨6671, 6679, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_78 :
    pcp000_odBoxOk 2
      ⟨6679, 6687, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_79 :
    pcp000_odBoxOk 2
      ⟨6687, 6695, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_80 :
    pcp000_odBoxOk 2
      ⟨6695, 6703, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_81 :
    pcp000_odBoxOk 2
      ⟨6703, 6711, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_82 :
    pcp000_odBoxOk 2
      ⟨6711, 6719, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_83 :
    pcp000_odBoxOk 2
      ⟨6719, 6727, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_84 :
    pcp000_odBoxOk 2
      ⟨6727, 6735, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_85 :
    pcp000_odBoxOk 2
      ⟨6735, 6743, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_86 :
    pcp000_odBoxOk 2
      ⟨6743, 6751, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_87 :
    pcp000_odBoxOk 2
      ⟨6751, 6759, 1024, 42, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_88 :
    pcp000_odBoxOk 2
      ⟨6759, 6767, 1024, 42, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_89 :
    pcp000_odBoxOk 2
      ⟨6767, 6771, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_90 :
    pcp000_odBoxOk 2
      ⟨6771, 6775, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_91 :
    pcp000_odBoxOk 2
      ⟨6775, 6779, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_92 :
    pcp000_odBoxOk 2
      ⟨6779, 6783, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_93 :
    pcp000_odBoxOk 2
      ⟨6783, 6787, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_94 :
    pcp000_odBoxOk 2
      ⟨6787, 6791, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_95 :
    pcp000_odBoxOk 2
      ⟨6791, 6795, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_96 :
    pcp000_odBoxOk 2
      ⟨6795, 6799, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_97 :
    pcp000_odBoxOk 2
      ⟨6799, 6803, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_98 :
    pcp000_odBoxOk 2
      ⟨6803, 6807, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_99 :
    pcp000_odBoxOk 2
      ⟨6807, 6811, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_100 :
    pcp000_odBoxOk 2
      ⟨6811, 6815, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_101 :
    pcp000_odBoxOk 2
      ⟨6815, 6819, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_102 :
    pcp000_odBoxOk 2
      ⟨6819, 6823, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_103 :
    pcp000_odBoxOk 2
      ⟨6823, 6827, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_104 :
    pcp000_odBoxOk 2
      ⟨6827, 6831, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_105 :
    pcp000_odBoxOk 2
      ⟨6831, 6835, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_106 :
    pcp000_odBoxOk 2
      ⟨6835, 6839, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_107 :
    pcp000_odBoxOk 2
      ⟨6839, 6843, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_108 :
    pcp000_odBoxOk 2
      ⟨6843, 6847, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_109 :
    pcp000_odBoxOk 2
      ⟨6847, 6851, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_110 :
    pcp000_odBoxOk 2
      ⟨6851, 6855, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_111 :
    pcp000_odBoxOk 2
      ⟨6855, 6859, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_112 :
    pcp000_odBoxOk 2
      ⟨6859, 6863, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_113 :
    pcp000_odBoxOk 2
      ⟨6863, 6867, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_114 :
    pcp000_odBoxOk 2
      ⟨6867, 6875, 1024, 42, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_115 :
    pcp000_odBoxOk 2
      ⟨6875, 6883, 1024, 42, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_116 :
    pcp000_odBoxOk 2
      ⟨6883, 6891, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_117 :
    pcp000_odBoxOk 2
      ⟨6891, 6899, 1024, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_118 :
    pcp000_odBoxOk 2
      ⟨6899, 6907, 1024, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_119 :
    pcp000_odBoxOk 2
      ⟨6907, 6915, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_120 :
    pcp000_odBoxOk 2
      ⟨6915, 6923, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_121 :
    pcp000_odBoxOk 2
      ⟨6923, 6931, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_122 :
    pcp000_odBoxOk 2
      ⟨6931, 6939, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_123 :
    pcp000_odBoxOk 2
      ⟨6939, 6947, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_124 :
    pcp000_odBoxOk 2
      ⟨6947, 6955, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_125 :
    pcp000_odBoxOk 2
      ⟨6955, 6963, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_126 :
    pcp000_odBoxOk 2
      ⟨6963, 6971, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_127 :
    pcp000_odBoxOk 2
      ⟨6971, 6979, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_128 :
    pcp000_odBoxOk 2
      ⟨6979, 6987, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_129 :
    pcp000_odBoxOk 2
      ⟨6987, 6995, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_130 :
    pcp000_odBoxOk 2
      ⟨6995, 7003, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_131 :
    pcp000_odBoxOk 2
      ⟨7003, 7019, 1024, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_132 :
    pcp000_odBoxOk 2
      ⟨7019, 7035, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_133 :
    pcp000_odBoxOk 2
      ⟨7035, 7051, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_134 :
    pcp000_odBoxOk 2
      ⟨7051, 7067, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_135 :
    pcp000_odBoxOk 2
      ⟨7067, 7083, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_136 :
    pcp000_odBoxOk 2
      ⟨7083, 7099, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_137 :
    pcp000_odBoxOk 2
      ⟨7099, 7115, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_138 :
    pcp000_odBoxOk 2
      ⟨7115, 7131, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_139 :
    pcp000_odBoxOk 2
      ⟨7131, 7147, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_140 :
    pcp000_odBoxOk 2
      ⟨7147, 7163, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_141 :
    pcp000_odBoxOk 2
      ⟨7163, 7179, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_142 :
    pcp000_odBoxOk 2
      ⟨7179, 7195, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_143 :
    pcp000_odBoxOk 2
      ⟨7195, 7211, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_144 :
    pcp000_odBoxOk 2
      ⟨7211, 7227, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_145 :
    pcp000_odBoxOk 2
      ⟨7227, 7243, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_146 :
    pcp000_odBoxOk 2
      ⟨7243, 7259, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_147 :
    pcp000_odBoxOk 2
      ⟨7259, 7275, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_148 :
    pcp000_odBoxOk 2
      ⟨7275, 7307, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_149 :
    pcp000_odBoxOk 2
      ⟨7307, 7339, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_150 :
    pcp000_odBoxOk 2
      ⟨7339, 7371, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_151 :
    pcp000_odBoxOk 2
      ⟨7371, 7403, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_152 :
    pcp000_odBoxOk 2
      ⟨7403, 7435, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_153 :
    pcp000_odBoxOk 2
      ⟨7435, 7467, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_154 :
    pcp000_odBoxOk 2
      ⟨7467, 7499, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_155 :
    pcp000_odBoxOk 2
      ⟨7499, 7531, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_156 :
    pcp000_odBoxOk 2
      ⟨7531, 7563, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_157 :
    pcp000_odBoxOk 2
      ⟨7563, 7595, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_158 :
    pcp000_odBoxOk 2
      ⟨7595, 7627, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_159 :
    pcp000_odBoxOk 2
      ⟨7627, 7659, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_160 :
    pcp000_odBoxOk 2
      ⟨7659, 7691, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_161 :
    pcp000_odBoxOk 2
      ⟨7691, 7723, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_162 :
    pcp000_odBoxOk 2
      ⟨7723, 7755, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_163 :
    pcp000_odBoxOk 2
      ⟨7755, 7787, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_164 :
    pcp000_odBoxOk 2
      ⟨7787, 7851, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_165 :
    pcp000_odBoxOk 2
      ⟨7851, 7915, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_166 :
    pcp000_odBoxOk 2
      ⟨7915, 7979, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_167 :
    pcp000_odBoxOk 2
      ⟨7979, 8043, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_168 :
    pcp000_odBoxOk 2
      ⟨8043, 8107, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_169 :
    pcp000_odBoxOk 2
      ⟨8107, 8171, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_170 :
    pcp000_odBoxOk 2
      ⟨8171, 8235, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_171 :
    pcp000_odBoxOk 2
      ⟨8235, 8299, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_172 :
    pcp000_odBoxOk 2
      ⟨8299, 8363, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_173 :
    pcp000_odBoxOk 2
      ⟨8363, 8427, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_174 :
    pcp000_odBoxOk 2
      ⟨8427, 8491, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_175 :
    pcp000_odBoxOk 2
      ⟨8491, 8555, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_176 :
    pcp000_odBoxOk 2
      ⟨8555, 8619, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_177 :
    pcp000_odBoxOk 2
      ⟨8619, 8683, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_178 :
    pcp000_odBoxOk 2
      ⟨8683, 8747, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_179 :
    pcp000_odBoxOk 2
      ⟨8747, 8875, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_180 :
    pcp000_odBoxOk 2
      ⟨8875, 9003, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_181 :
    pcp000_odBoxOk 2
      ⟨9003, 9131, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_182 :
    pcp000_odBoxOk 2
      ⟨9131, 9259, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_183 :
    pcp000_odBoxOk 2
      ⟨9259, 9387, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_184 :
    pcp000_odBoxOk 2
      ⟨9387, 9515, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_185 :
    pcp000_odBoxOk 2
      ⟨9515, 9643, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_186 :
    pcp000_odBoxOk 2
      ⟨9643, 9771, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_187 :
    pcp000_odBoxOk 2
      ⟨9771, 9899, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_188 :
    pcp000_odBoxOk 2
      ⟨9899, 10027, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_189 :
    pcp000_odBoxOk 2
      ⟨10027, 10155, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_190 :
    pcp000_odBoxOk 2
      ⟨10155, 10283, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_191 :
    pcp000_odBoxOk 2
      ⟨10283, 10411, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_192 :
    pcp000_odBoxOk 2
      ⟨10411, 10667, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_193 :
    pcp000_odBoxOk 2
      ⟨10667, 10923, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_194 :
    pcp000_odBoxOk 2
      ⟨10923, 11179, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_195 :
    pcp000_odBoxOk 2
      ⟨11179, 11435, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_196 :
    pcp000_odBoxOk 2
      ⟨11435, 11691, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_197 :
    pcp000_odBoxOk 2
      ⟨11691, 11947, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_198 :
    pcp000_odBoxOk 2
      ⟨11947, 12203, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_199 :
    pcp000_odBoxOk 2
      ⟨12203, 12459, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_200 :
    pcp000_odBoxOk 2
      ⟨12459, 12715, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_201 :
    pcp000_odBoxOk 2
      ⟨12715, 12971, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_202 :
    pcp000_odBoxOk 2
      ⟨12971, 13227, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_203 :
    pcp000_odBoxOk 2
      ⟨13227, 13483, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_204 :
    pcp000_odBoxOk 2
      ⟨13483, 13739, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_205 :
    pcp000_odBoxOk 2
      ⟨13739, 13995, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_206 :
    pcp000_odBoxOk 2
      ⟨13995, 14507, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_207 :
    pcp000_odBoxOk 2
      ⟨14507, 15019, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_208 :
    pcp000_odBoxOk 2
      ⟨15019, 15531, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_209 :
    pcp000_odBoxOk 2
      ⟨15531, 16043, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_210 :
    pcp000_odBoxOk 2
      ⟨16043, 16555, 1024, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_211 :
    pcp000_odBoxOk 2
      ⟨16555, 17067, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_212 :
    pcp000_odBoxOk 2
      ⟨17067, 17579, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_213 :
    pcp000_odBoxOk 2
      ⟨17579, 18091, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_214 :
    pcp000_odBoxOk 2
      ⟨18091, 18603, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_215 :
    pcp000_odBoxOk 2
      ⟨18603, 19115, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_216 :
    pcp000_odBoxOk 2
      ⟨19115, 19627, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_217 :
    pcp000_odBoxOk 2
      ⟨19627, 20139, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_218 :
    pcp000_odBoxOk 2
      ⟨20139, 20651, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_219 :
    pcp000_odBoxOk 2
      ⟨20651, 21163, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_220 :
    pcp000_odBoxOk 2
      ⟨21163, 22187, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_221 :
    pcp000_odBoxOk 2
      ⟨22187, 23211, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_222 :
    pcp000_odBoxOk 2
      ⟨23211, 24235, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_223 :
    pcp000_odBoxOk 2
      ⟨24235, 25259, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_224 :
    pcp000_odBoxOk 2
      ⟨25259, 26283, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_225 :
    pcp000_odBoxOk 2
      ⟨26283, 27307, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_226 :
    pcp000_odBoxOk 2
      ⟨27307, 28331, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_227 :
    pcp000_odBoxOk 2
      ⟨28331, 29355, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_228 :
    pcp000_odBoxOk 2
      ⟨29355, 30379, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_229 :
    pcp000_odBoxOk 2
      ⟨30379, 31403, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_230 :
    pcp000_odBoxOk 2
      ⟨31403, 32427, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_231 :
    pcp000_odBoxOk 2
      ⟨32427, 33451, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_232 :
    pcp000_odBoxOk 2
      ⟨33451, 34475, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_233 :
    pcp000_odBoxOk 2
      ⟨34475, 35499, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_234 :
    pcp000_odBoxOk 2
      ⟨35499, 37547, 1024, 14, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_235 :
    pcp000_odBoxOk 2
      ⟨37547, 39595, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_236 :
    pcp000_odBoxOk 2
      ⟨39595, 41643, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_237 :
    pcp000_odBoxOk 2
      ⟨41643, 43691, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_238 :
    pcp000_odBoxOk 2
      ⟨43691, 45739, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_239 :
    pcp000_odBoxOk 2
      ⟨91478, 94891, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp000_od2_s1_240 :
    pcp000_odBoxOk 2
      ⟨94891, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp000_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5909, 5911, 1024, 49, 16, 1, false⟩, ⟨5911, 5915, 1024, 49, 17, 1, false⟩,
   ⟨5915, 5919, 1024, 49, 16, 1, false⟩, ⟨5919, 5923, 1024, 49, 16, 1, false⟩,
   ⟨5923, 5927, 1024, 49, 15, 1, false⟩, ⟨5927, 5935, 1024, 43, 17, 2, false⟩,
   ⟨5935, 5943, 1024, 43, 17, 1, false⟩, ⟨5943, 5951, 1024, 43, 16, 1, false⟩,
   ⟨5951, 5959, 1024, 43, 15, 1, false⟩, ⟨5959, 5967, 1024, 43, 15, 1, false⟩,
   ⟨5967, 5975, 1024, 43, 15, 1, false⟩, ⟨5975, 5983, 1024, 43, 15, 1, false⟩,
   ⟨5983, 5991, 1024, 43, 15, 1, false⟩, ⟨5991, 5999, 1024, 43, 15, 1, false⟩,
   ⟨5999, 6007, 1024, 43, 14, 1, false⟩, ⟨6007, 6015, 1024, 43, 14, 1, false⟩,
   ⟨6015, 6023, 1024, 43, 14, 1, false⟩, ⟨6023, 6031, 1024, 43, 14, 1, false⟩,
   ⟨6031, 6039, 1024, 43, 14, 1, false⟩, ⟨6039, 6047, 1024, 43, 14, 1, false⟩,
   ⟨6047, 6055, 1024, 43, 14, 1, false⟩, ⟨6055, 6063, 1024, 43, 14, 1, false⟩,
   ⟨6063, 6071, 1024, 43, 14, 1, false⟩, ⟨6071, 6079, 1024, 43, 14, 1, false⟩,
   ⟨6079, 6087, 1024, 43, 13, 1, false⟩, ⟨6087, 6095, 1024, 43, 13, 1, false⟩,
   ⟨6095, 6103, 1024, 43, 13, 1, false⟩, ⟨6103, 6111, 1024, 43, 13, 1, false⟩,
   ⟨6111, 6119, 1024, 43, 13, 1, false⟩, ⟨6119, 6127, 1024, 43, 13, 1, false⟩,
   ⟨6127, 6143, 1024, 43, 16, 2, false⟩, ⟨6143, 6159, 1024, 43, 17, 1, false⟩,
   ⟨6159, 6175, 1024, 42, 16, 1, false⟩, ⟨6175, 6191, 1024, 42, 15, 1, false⟩,
   ⟨6191, 6207, 1024, 42, 15, 1, false⟩, ⟨6207, 6223, 1024, 42, 15, 1, false⟩,
   ⟨6223, 6239, 1024, 42, 15, 1, false⟩, ⟨6239, 6255, 1024, 42, 15, 1, false⟩,
   ⟨6255, 6271, 1024, 42, 15, 1, false⟩, ⟨6271, 6287, 1024, 42, 15, 1, false⟩,
   ⟨6287, 6303, 1024, 42, 15, 1, false⟩, ⟨6303, 6319, 1024, 42, 15, 1, false⟩,
   ⟨6319, 6335, 1024, 42, 15, 1, false⟩, ⟨6335, 6351, 1024, 42, 15, 1, false⟩,
   ⟨6351, 6367, 1024, 42, 15, 1, false⟩, ⟨6367, 6383, 1024, 42, 15, 1, false⟩,
   ⟨6383, 6399, 1024, 42, 15, 1, false⟩, ⟨6399, 6415, 1024, 42, 15, 1, false⟩,
   ⟨6415, 6431, 1024, 42, 15, 1, false⟩, ⟨6431, 6447, 1024, 42, 15, 1, false⟩,
   ⟨6447, 6463, 1024, 42, 16, 1, false⟩, ⟨6463, 6471, 1024, 42, 13, 1, false⟩,
   ⟨6471, 6479, 1024, 42, 13, 1, false⟩, ⟨6479, 6487, 1024, 42, 13, 1, false⟩,
   ⟨6487, 6495, 1024, 42, 13, 1, false⟩, ⟨6495, 6503, 1024, 42, 13, 1, false⟩,
   ⟨6503, 6511, 1024, 42, 13, 1, false⟩, ⟨6511, 6519, 1024, 42, 13, 1, false⟩,
   ⟨6519, 6527, 1024, 42, 13, 1, false⟩, ⟨6527, 6535, 1024, 42, 13, 1, false⟩]
def pcp000_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6535, 6543, 1024, 42, 13, 1, false⟩, ⟨6543, 6551, 1024, 42, 13, 1, false⟩,
   ⟨6551, 6559, 1024, 42, 13, 1, false⟩, ⟨6559, 6567, 1024, 42, 13, 1, false⟩,
   ⟨6567, 6575, 1024, 42, 13, 1, false⟩, ⟨6575, 6583, 1024, 42, 13, 1, false⟩,
   ⟨6583, 6591, 1024, 42, 14, 1, false⟩, ⟨6591, 6599, 1024, 42, 14, 1, false⟩,
   ⟨6599, 6607, 1024, 42, 14, 1, false⟩, ⟨6607, 6615, 1024, 42, 14, 1, false⟩,
   ⟨6615, 6623, 1024, 42, 14, 1, false⟩, ⟨6623, 6631, 1024, 42, 14, 1, false⟩,
   ⟨6631, 6639, 1024, 42, 14, 1, false⟩, ⟨6639, 6647, 1024, 42, 14, 1, false⟩,
   ⟨6647, 6655, 1024, 42, 14, 1, false⟩, ⟨6655, 6663, 1024, 42, 14, 1, false⟩,
   ⟨6663, 6671, 1024, 42, 14, 1, false⟩, ⟨6671, 6679, 1024, 42, 15, 1, false⟩,
   ⟨6679, 6687, 1024, 42, 15, 1, false⟩, ⟨6687, 6695, 1024, 42, 15, 1, false⟩,
   ⟨6695, 6703, 1024, 42, 15, 1, false⟩, ⟨6703, 6711, 1024, 42, 15, 1, false⟩,
   ⟨6711, 6719, 1024, 42, 15, 1, false⟩, ⟨6719, 6727, 1024, 42, 15, 1, false⟩,
   ⟨6727, 6735, 1024, 42, 15, 1, false⟩, ⟨6735, 6743, 1024, 42, 16, 1, false⟩,
   ⟨6743, 6751, 1024, 42, 17, 1, false⟩, ⟨6751, 6759, 1024, 42, 16, 2, false⟩,
   ⟨6759, 6767, 1024, 42, 17, 2, false⟩, ⟨6767, 6771, 1024, 48, 15, 1, false⟩,
   ⟨6771, 6775, 1024, 48, 15, 1, false⟩, ⟨6775, 6779, 1024, 48, 15, 1, false⟩,
   ⟨6779, 6783, 1024, 48, 15, 1, false⟩, ⟨6783, 6787, 1024, 48, 15, 1, false⟩,
   ⟨6787, 6791, 1024, 48, 15, 1, false⟩, ⟨6791, 6795, 1024, 48, 16, 1, false⟩,
   ⟨6795, 6799, 1024, 48, 16, 1, false⟩, ⟨6799, 6803, 1024, 48, 16, 1, false⟩,
   ⟨6803, 6807, 1024, 48, 16, 1, false⟩, ⟨6807, 6811, 1024, 48, 16, 1, false⟩,
   ⟨6811, 6815, 1024, 48, 16, 1, false⟩, ⟨6815, 6819, 1024, 48, 16, 1, false⟩,
   ⟨6819, 6823, 1024, 48, 17, 1, false⟩, ⟨6823, 6827, 1024, 48, 17, 1, false⟩,
   ⟨6827, 6831, 1024, 48, 17, 1, false⟩, ⟨6831, 6835, 1024, 48, 16, 1, false⟩,
   ⟨6835, 6839, 1024, 48, 16, 1, false⟩, ⟨6839, 6843, 1024, 48, 16, 1, false⟩,
   ⟨6843, 6847, 1024, 48, 16, 1, false⟩, ⟨6847, 6851, 1024, 48, 16, 1, false⟩,
   ⟨6851, 6855, 1024, 48, 16, 1, false⟩, ⟨6855, 6859, 1024, 48, 15, 1, false⟩,
   ⟨6859, 6863, 1024, 48, 15, 1, false⟩, ⟨6863, 6867, 1024, 48, 15, 1, false⟩,
   ⟨6867, 6875, 1024, 42, 17, 2, false⟩, ⟨6875, 6883, 1024, 42, 16, 2, false⟩,
   ⟨6883, 6891, 1024, 42, 15, 2, false⟩, ⟨6891, 6899, 1024, 42, 17, 1, false⟩,
   ⟨6899, 6907, 1024, 42, 16, 1, false⟩, ⟨6907, 6915, 1024, 42, 15, 1, false⟩]
def pcp000_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨6915, 6923, 1024, 42, 15, 1, false⟩, ⟨6923, 6931, 1024, 42, 15, 1, false⟩,
   ⟨6931, 6939, 1024, 42, 15, 1, false⟩, ⟨6939, 6947, 1024, 42, 14, 1, false⟩,
   ⟨6947, 6955, 1024, 42, 14, 1, false⟩, ⟨6955, 6963, 1024, 42, 14, 1, false⟩,
   ⟨6963, 6971, 1024, 42, 14, 1, false⟩, ⟨6971, 6979, 1024, 42, 13, 1, false⟩,
   ⟨6979, 6987, 1024, 42, 13, 1, false⟩, ⟨6987, 6995, 1024, 42, 13, 1, false⟩,
   ⟨6995, 7003, 1024, 42, 13, 1, false⟩, ⟨7003, 7019, 1024, 42, 15, 2, false⟩,
   ⟨7019, 7035, 1024, 42, 15, 1, false⟩, ⟨7035, 7051, 1024, 42, 14, 1, false⟩,
   ⟨7051, 7067, 1024, 42, 13, 1, false⟩, ⟨7067, 7083, 1024, 42, 13, 1, false⟩,
   ⟨7083, 7099, 1024, 42, 13, 1, false⟩, ⟨7099, 7115, 1024, 42, 13, 1, false⟩,
   ⟨7115, 7131, 1024, 42, 13, 1, false⟩, ⟨7131, 7147, 1024, 42, 13, 1, false⟩,
   ⟨7147, 7163, 1024, 42, 12, 1, false⟩, ⟨7163, 7179, 1024, 42, 12, 1, false⟩,
   ⟨7179, 7195, 1024, 41, 12, 1, false⟩, ⟨7195, 7211, 1024, 41, 12, 1, false⟩,
   ⟨7211, 7227, 1024, 41, 11, 1, false⟩, ⟨7227, 7243, 1024, 41, 11, 1, false⟩,
   ⟨7243, 7259, 1024, 41, 11, 1, false⟩, ⟨7259, 7275, 1024, 41, 11, 1, false⟩,
   ⟨7275, 7307, 1024, 41, 13, 1, false⟩, ⟨7307, 7339, 1024, 41, 13, 1, false⟩,
   ⟨7339, 7371, 1024, 41, 12, 1, false⟩, ⟨7371, 7403, 1024, 41, 12, 1, false⟩,
   ⟨7403, 7435, 1024, 41, 11, 1, false⟩, ⟨7435, 7467, 1024, 41, 11, 1, false⟩,
   ⟨7467, 7499, 1024, 41, 11, 1, false⟩, ⟨7499, 7531, 1024, 41, 11, 1, false⟩,
   ⟨7531, 7563, 1024, 41, 11, 1, false⟩, ⟨7563, 7595, 1024, 41, 11, 1, false⟩,
   ⟨7595, 7627, 1024, 41, 10, 1, false⟩, ⟨7627, 7659, 1024, 41, 10, 1, false⟩,
   ⟨7659, 7691, 1024, 41, 10, 1, false⟩, ⟨7691, 7723, 1024, 41, 10, 1, false⟩,
   ⟨7723, 7755, 1024, 41, 10, 1, false⟩, ⟨7755, 7787, 1024, 41, 9, 1, false⟩,
   ⟨7787, 7851, 1024, 41, 12, 1, false⟩, ⟨7851, 7915, 1024, 41, 11, 1, false⟩,
   ⟨7915, 7979, 1024, 41, 11, 1, false⟩, ⟨7979, 8043, 1024, 41, 10, 1, false⟩,
   ⟨8043, 8107, 1024, 41, 10, 1, false⟩, ⟨8107, 8171, 1024, 41, 9, 1, false⟩,
   ⟨8171, 8235, 1024, 41, 9, 1, false⟩, ⟨8235, 8299, 1024, 40, 9, 1, false⟩,
   ⟨8299, 8363, 1024, 40, 9, 1, false⟩, ⟨8363, 8427, 1024, 40, 9, 1, false⟩,
   ⟨8427, 8491, 1024, 40, 9, 1, false⟩, ⟨8491, 8555, 1024, 40, 9, 1, false⟩,
   ⟨8555, 8619, 1024, 40, 8, 1, false⟩, ⟨8619, 8683, 1024, 40, 8, 1, false⟩,
   ⟨8683, 8747, 1024, 40, 8, 1, false⟩, ⟨8747, 8875, 1024, 40, 11, 1, false⟩]
def pcp000_od2_s1_boxes_c3 : List OddFastBox :=
  [⟨8875, 9003, 1024, 40, 9, 1, false⟩, ⟨9003, 9131, 1024, 40, 9, 1, false⟩,
   ⟨9131, 9259, 1024, 40, 8, 1, false⟩, ⟨9259, 9387, 1024, 39, 8, 1, false⟩,
   ⟨9387, 9515, 1024, 39, 8, 1, false⟩, ⟨9515, 9643, 1024, 39, 7, 1, false⟩,
   ⟨9643, 9771, 1024, 39, 7, 1, false⟩, ⟨9771, 9899, 1024, 39, 7, 1, false⟩,
   ⟨9899, 10027, 1024, 39, 7, 1, false⟩, ⟨10027, 10155, 1024, 39, 7, 1, false⟩,
   ⟨10155, 10283, 1024, 39, 7, 1, false⟩, ⟨10283, 10411, 1024, 38, 7, 1, false⟩,
   ⟨10411, 10667, 1024, 38, 10, 1, false⟩, ⟨10667, 10923, 1024, 38, 8, 1, false⟩,
   ⟨10923, 11179, 1024, 38, 7, 1, false⟩, ⟨11179, 11435, 1024, 38, 7, 1, false⟩,
   ⟨11435, 11691, 1024, 37, 7, 1, false⟩, ⟨11691, 11947, 1024, 37, 6, 1, false⟩,
   ⟨11947, 12203, 1024, 37, 6, 1, false⟩, ⟨12203, 12459, 1024, 37, 6, 1, false⟩,
   ⟨12459, 12715, 1024, 36, 5, 1, false⟩, ⟨12715, 12971, 1024, 36, 5, 1, false⟩,
   ⟨12971, 13227, 1024, 36, 5, 1, false⟩, ⟨13227, 13483, 1024, 36, 5, 1, false⟩,
   ⟨13483, 13739, 1024, 35, 5, 1, false⟩, ⟨13739, 13995, 1024, 35, 5, 1, false⟩,
   ⟨13995, 14507, 1024, 35, 7, 1, false⟩, ⟨14507, 15019, 1024, 34, 6, 1, false⟩,
   ⟨15019, 15531, 1024, 34, 6, 1, false⟩, ⟨15531, 16043, 1024, 33, 5, 1, false⟩,
   ⟨16043, 16555, 1024, 33, 7, 0, false⟩, ⟨16555, 17067, 1024, 32, 5, 0, false⟩,
   ⟨17067, 17579, 1024, 32, 5, 0, false⟩, ⟨17579, 18091, 1024, 31, 5, 0, false⟩,
   ⟨18091, 18603, 1024, 31, 5, 0, false⟩, ⟨18603, 19115, 1024, 30, 5, 0, false⟩,
   ⟨19115, 19627, 1024, 30, 5, 0, false⟩, ⟨19627, 20139, 1024, 29, 4, 0, false⟩,
   ⟨20139, 20651, 1024, 29, 4, 0, false⟩, ⟨20651, 21163, 1024, 28, 4, 0, false⟩,
   ⟨21163, 22187, 1024, 28, 7, 1, false⟩, ⟨22187, 23211, 1024, 27, 6, 0, false⟩,
   ⟨23211, 24235, 1024, 26, 5, 0, false⟩, ⟨24235, 25259, 1024, 25, 5, 0, false⟩,
   ⟨25259, 26283, 1024, 24, 5, 0, false⟩, ⟨26283, 27307, 1024, 23, 5, 0, false⟩,
   ⟨27307, 28331, 1024, 22, 5, 0, false⟩, ⟨28331, 29355, 1024, 21, 4, 0, false⟩,
   ⟨29355, 30379, 1024, 20, 4, 0, false⟩, ⟨30379, 31403, 1024, 19, 4, 0, false⟩,
   ⟨31403, 32427, 1024, 18, 4, 0, false⟩, ⟨32427, 33451, 1024, 17, 4, 0, false⟩,
   ⟨33451, 34475, 1024, 16, 4, 0, false⟩, ⟨34475, 35499, 1024, 15, 4, 0, false⟩,
   ⟨35499, 37547, 1024, 14, 7, 1, false⟩, ⟨37547, 39595, 1024, 12, 5, 0, false⟩,
   ⟨39595, 41643, 1024, 10, 5, 0, false⟩, ⟨41643, 43691, 1024, 8, 5, 0, false⟩,
   ⟨43691, 45739, 1024, 6, 5, 0, false⟩, ⟨91478, 94891, 2048, 4, 3, 0, false⟩]
def pcp000_od2_s1_boxes_c4 : List OddFastBox :=
  [⟨94891, 98304, 2048, 2, 2, 0, false⟩]
def pcp000_od2_s1_boxes : List OddFastBox :=
  pcp000_od2_s1_boxes_c0 ++ pcp000_od2_s1_boxes_c1 ++ pcp000_od2_s1_boxes_c2 ++
  pcp000_od2_s1_boxes_c3 ++ pcp000_od2_s1_boxes_c4
private theorem pcp000_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      6535 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      5909 1024 (pcp000_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_59 <|
  hr
private theorem pcp000_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      6915 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      6535 1024 (pcp000_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_119 <|
  hr
private theorem pcp000_od2_s1_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      8875 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      6915 1024 (pcp000_od2_s1_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_179 <|
  hr
private theorem pcp000_od2_s1_ok_s3 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      94891 2048 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      8875 1024 (pcp000_od2_s1_boxes_c3 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_180 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_181 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_182 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_183 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_184 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_185 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_186 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_187 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_188 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_189 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_190 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_191 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_192 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_193 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_194 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_195 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_196 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_197 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_198 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_199 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_200 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_201 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_202 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_203 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_204 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_205 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_206 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_207 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_208 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_209 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_210 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_211 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_212 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_213 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_214 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_215 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_216 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_217 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_218 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_219 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_220 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_221 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_222 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_223 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_224 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_225 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_226 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_227 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_228 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_229 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_230 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_231 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_232 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_233 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_234 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_235 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_236 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_237 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_238 <|
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_239 <|
  hr
private theorem pcp000_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      94891 2048 pcp000_od2_s1_boxes_c4 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp000_od2_s1_240 <|
  checkOddSegFast_nil (by decide)
theorem pcp000_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp000_pPos pcp000_pNeg pcp000_pPosCol pcp000_pNegCol
      2060 2068 5568 5577 4000 2 48 1 98304 2048
      5909 1024 pcp000_od2_s1_boxes = true :=
  pcp000_od2_s1_ok_s0 <|
  pcp000_od2_s1_ok_s1 <|
  pcp000_od2_s1_ok_s2 <|
  pcp000_od2_s1_ok_s3 <|
  pcp000_od2_s1_ok_last

theorem pcp000_od2_s1 :
    OnRect 2060 2068 5568 5577 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp000_alpha 48 1 2
        5909 1024 98304 2048) :=
  pcp000_oddSeg 2 5909 1024 (by decide) 98304 2048 (by decide)
    pcp000_od2_s1_boxes rfl pcp000_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
