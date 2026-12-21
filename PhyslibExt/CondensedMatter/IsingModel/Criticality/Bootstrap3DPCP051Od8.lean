/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Odd Continuum Chunk 8 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_od8_s0_0 :
    pcp051_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_1 :
    pcp051_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_2 :
    pcp051_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_3 :
    pcp051_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_4 :
    pcp051_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_5 :
    pcp051_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_6 :
    pcp051_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_7 :
    pcp051_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_8 :
    pcp051_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_9 :
    pcp051_odBoxOk 8
      ⟨157, 158, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_10 :
    pcp051_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_11 :
    pcp051_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_12 :
    pcp051_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_13 :
    pcp051_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_14 :
    pcp051_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_15 :
    pcp051_odBoxOk 8
      ⟨321, 322, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_16 :
    pcp051_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_17 :
    pcp051_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_18 :
    pcp051_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_19 :
    pcp051_odBoxOk 8
      ⟨647, 648, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_20 :
    pcp051_odBoxOk 8
      ⟨1296, 1297, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_21 :
    pcp051_odBoxOk 8
      ⟨1297, 1298, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_22 :
    pcp051_odBoxOk 8
      ⟨2596, 2597, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s0_23 :
    pcp051_odBoxOk 8
      ⟨5194, 5195, 512, 44, 15, 2, false⟩ = true := by
  decide +kernel
def pcp051_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 11, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨321, 322, 32, 38, 12, 1, false⟩,
   ⟨644, 645, 64, 38, 11, 1, false⟩, ⟨645, 646, 64, 38, 11, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨647, 648, 64, 38, 13, 1, false⟩,
   ⟨1296, 1297, 128, 38, 12, 1, false⟩, ⟨1297, 1298, 128, 38, 13, 1, false⟩,
   ⟨2596, 2597, 256, 44, 14, 1, false⟩, ⟨5194, 5195, 512, 44, 15, 2, false⟩]
theorem pcp051_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 8 48 1 5195 512 72 8 pcp051_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od8_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 8
        72 8 5195 512) :=
  pcp051_oddSeg 8 72 8 (by decide) 5195 512 (by decide)
    pcp051_od8_s0_boxes rfl pcp051_od8_s0_ok

theorem pcp051_od8_s1_0 :
    pcp051_odBoxOk 8
      ⟨5227, 5229, 512, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_1 :
    pcp051_odBoxOk 8
      ⟨5229, 5233, 512, 38, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_2 :
    pcp051_odBoxOk 8
      ⟨5233, 5237, 512, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_3 :
    pcp051_odBoxOk 8
      ⟨5237, 5245, 512, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_4 :
    pcp051_odBoxOk 8
      ⟨5245, 5253, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_5 :
    pcp051_odBoxOk 8
      ⟨5253, 5261, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_6 :
    pcp051_odBoxOk 8
      ⟨5261, 5269, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_7 :
    pcp051_odBoxOk 8
      ⟨5269, 5285, 512, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_8 :
    pcp051_odBoxOk 8
      ⟨5285, 5301, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_9 :
    pcp051_odBoxOk 8
      ⟨5301, 5317, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_10 :
    pcp051_odBoxOk 8
      ⟨5317, 5333, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_11 :
    pcp051_odBoxOk 8
      ⟨5333, 5349, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_12 :
    pcp051_odBoxOk 8
      ⟨5349, 5365, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_13 :
    pcp051_odBoxOk 8
      ⟨5365, 5381, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_14 :
    pcp051_odBoxOk 8
      ⟨5381, 5397, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_15 :
    pcp051_odBoxOk 8
      ⟨5397, 5429, 512, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_16 :
    pcp051_odBoxOk 8
      ⟨5429, 5461, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_17 :
    pcp051_odBoxOk 8
      ⟨5461, 5493, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_18 :
    pcp051_odBoxOk 8
      ⟨5493, 5525, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_19 :
    pcp051_odBoxOk 8
      ⟨5525, 5557, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_20 :
    pcp051_odBoxOk 8
      ⟨5557, 5589, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_21 :
    pcp051_odBoxOk 8
      ⟨5589, 5621, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_22 :
    pcp051_odBoxOk 8
      ⟨5621, 5653, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_23 :
    pcp051_odBoxOk 8
      ⟨5653, 5685, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_24 :
    pcp051_odBoxOk 8
      ⟨5685, 5717, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_25 :
    pcp051_odBoxOk 8
      ⟨5717, 5749, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_26 :
    pcp051_odBoxOk 8
      ⟨5749, 5781, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_27 :
    pcp051_odBoxOk 8
      ⟨5781, 5813, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_28 :
    pcp051_odBoxOk 8
      ⟨5813, 5845, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_29 :
    pcp051_odBoxOk 8
      ⟨5845, 5877, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_30 :
    pcp051_odBoxOk 8
      ⟨5877, 5909, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_31 :
    pcp051_odBoxOk 8
      ⟨5909, 5941, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_32 :
    pcp051_odBoxOk 8
      ⟨5941, 5973, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_33 :
    pcp051_odBoxOk 8
      ⟨5973, 6005, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_34 :
    pcp051_odBoxOk 8
      ⟨6005, 6069, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_35 :
    pcp051_odBoxOk 8
      ⟨6069, 6133, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_36 :
    pcp051_odBoxOk 8
      ⟨6133, 6197, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_37 :
    pcp051_odBoxOk 8
      ⟨6197, 6261, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_38 :
    pcp051_odBoxOk 8
      ⟨6261, 6325, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_39 :
    pcp051_odBoxOk 8
      ⟨6325, 6389, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_40 :
    pcp051_odBoxOk 8
      ⟨6389, 6453, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_41 :
    pcp051_odBoxOk 8
      ⟨6453, 6517, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_42 :
    pcp051_odBoxOk 8
      ⟨6517, 6581, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_43 :
    pcp051_odBoxOk 8
      ⟨6581, 6645, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_44 :
    pcp051_odBoxOk 8
      ⟨6645, 6709, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_45 :
    pcp051_odBoxOk 8
      ⟨6709, 6773, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_46 :
    pcp051_odBoxOk 8
      ⟨6773, 6837, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_47 :
    pcp051_odBoxOk 8
      ⟨6837, 6901, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_48 :
    pcp051_odBoxOk 8
      ⟨6901, 6965, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_49 :
    pcp051_odBoxOk 8
      ⟨6965, 7093, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_50 :
    pcp051_odBoxOk 8
      ⟨7093, 7221, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_51 :
    pcp051_odBoxOk 8
      ⟨7221, 7349, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_52 :
    pcp051_odBoxOk 8
      ⟨7349, 7477, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_53 :
    pcp051_odBoxOk 8
      ⟨7477, 7605, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_54 :
    pcp051_odBoxOk 8
      ⟨7605, 7733, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_55 :
    pcp051_odBoxOk 8
      ⟨7733, 7861, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_56 :
    pcp051_odBoxOk 8
      ⟨7861, 7989, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_57 :
    pcp051_odBoxOk 8
      ⟨7989, 8117, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_58 :
    pcp051_odBoxOk 8
      ⟨8117, 8373, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_59 :
    pcp051_odBoxOk 8
      ⟨8373, 8629, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_60 :
    pcp051_odBoxOk 8
      ⟨8629, 8885, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_61 :
    pcp051_odBoxOk 8
      ⟨8885, 9141, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_62 :
    pcp051_odBoxOk 8
      ⟨9141, 9397, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_63 :
    pcp051_odBoxOk 8
      ⟨9397, 9653, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_64 :
    pcp051_odBoxOk 8
      ⟨9653, 9909, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_65 :
    pcp051_odBoxOk 8
      ⟨9909, 10165, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_66 :
    pcp051_odBoxOk 8
      ⟨10165, 10677, 512, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_67 :
    pcp051_odBoxOk 8
      ⟨10677, 11189, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_68 :
    pcp051_odBoxOk 8
      ⟨11189, 11701, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_69 :
    pcp051_odBoxOk 8
      ⟨11701, 12213, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_70 :
    pcp051_odBoxOk 8
      ⟨12213, 12725, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_71 :
    pcp051_odBoxOk 8
      ⟨12725, 13237, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_72 :
    pcp051_odBoxOk 8
      ⟨13237, 13749, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_73 :
    pcp051_odBoxOk 8
      ⟨13749, 14261, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_74 :
    pcp051_odBoxOk 8
      ⟨14261, 14773, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_75 :
    pcp051_odBoxOk 8
      ⟨14773, 15797, 512, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_76 :
    pcp051_odBoxOk 8
      ⟨15797, 16821, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_77 :
    pcp051_odBoxOk 8
      ⟨16821, 17845, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_78 :
    pcp051_odBoxOk 8
      ⟨17845, 18869, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_79 :
    pcp051_odBoxOk 8
      ⟨18869, 19893, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_80 :
    pcp051_odBoxOk 8
      ⟨19893, 20917, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_81 :
    pcp051_odBoxOk 8
      ⟨20917, 21941, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_82 :
    pcp051_odBoxOk 8
      ⟨21941, 22965, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od8_s1_83 :
    pcp051_odBoxOk 8
      ⟨22965, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp051_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨5227, 5229, 512, 44, 15, 2, false⟩, ⟨5229, 5233, 512, 38, 15, 1, false⟩,
   ⟨5233, 5237, 512, 38, 13, 1, false⟩, ⟨5237, 5245, 512, 38, 14, 1, false⟩,
   ⟨5245, 5253, 512, 38, 11, 1, false⟩, ⟨5253, 5261, 512, 38, 11, 1, false⟩,
   ⟨5261, 5269, 512, 38, 11, 1, false⟩, ⟨5269, 5285, 512, 38, 14, 1, false⟩,
   ⟨5285, 5301, 512, 38, 11, 1, false⟩, ⟨5301, 5317, 512, 38, 10, 1, false⟩,
   ⟨5317, 5333, 512, 38, 10, 1, false⟩, ⟨5333, 5349, 512, 38, 9, 1, false⟩,
   ⟨5349, 5365, 512, 38, 9, 1, false⟩, ⟨5365, 5381, 512, 38, 9, 1, false⟩,
   ⟨5381, 5397, 512, 38, 9, 1, false⟩, ⟨5397, 5429, 512, 38, 11, 1, false⟩,
   ⟨5429, 5461, 512, 38, 10, 1, false⟩, ⟨5461, 5493, 512, 38, 9, 1, false⟩,
   ⟨5493, 5525, 512, 38, 9, 1, false⟩, ⟨5525, 5557, 512, 38, 9, 1, false⟩,
   ⟨5557, 5589, 512, 38, 9, 1, false⟩, ⟨5589, 5621, 512, 38, 8, 1, false⟩,
   ⟨5621, 5653, 512, 38, 8, 1, false⟩, ⟨5653, 5685, 512, 37, 8, 1, false⟩,
   ⟨5685, 5717, 512, 37, 8, 1, false⟩, ⟨5717, 5749, 512, 37, 8, 1, false⟩,
   ⟨5749, 5781, 512, 37, 8, 1, false⟩, ⟨5781, 5813, 512, 37, 7, 1, false⟩,
   ⟨5813, 5845, 512, 37, 7, 1, false⟩, ⟨5845, 5877, 512, 37, 7, 1, false⟩,
   ⟨5877, 5909, 512, 37, 7, 1, false⟩, ⟨5909, 5941, 512, 37, 7, 1, false⟩,
   ⟨5941, 5973, 512, 37, 7, 1, false⟩, ⟨5973, 6005, 512, 37, 7, 1, false⟩,
   ⟨6005, 6069, 512, 37, 10, 1, false⟩, ⟨6069, 6133, 512, 37, 9, 1, false⟩,
   ⟨6133, 6197, 512, 37, 9, 1, false⟩, ⟨6197, 6261, 512, 36, 8, 1, false⟩,
   ⟨6261, 6325, 512, 36, 8, 1, false⟩, ⟨6325, 6389, 512, 36, 8, 1, false⟩,
   ⟨6389, 6453, 512, 36, 7, 1, false⟩, ⟨6453, 6517, 512, 36, 7, 1, false⟩,
   ⟨6517, 6581, 512, 36, 7, 1, false⟩, ⟨6581, 6645, 512, 36, 7, 1, false⟩,
   ⟨6645, 6709, 512, 36, 7, 1, false⟩, ⟨6709, 6773, 512, 35, 7, 1, false⟩,
   ⟨6773, 6837, 512, 35, 7, 1, false⟩, ⟨6837, 6901, 512, 35, 7, 1, false⟩,
   ⟨6901, 6965, 512, 35, 6, 1, false⟩, ⟨6965, 7093, 512, 35, 8, 1, false⟩,
   ⟨7093, 7221, 512, 35, 7, 1, false⟩, ⟨7221, 7349, 512, 34, 7, 1, false⟩,
   ⟨7349, 7477, 512, 34, 7, 1, false⟩, ⟨7477, 7605, 512, 34, 6, 1, false⟩,
   ⟨7605, 7733, 512, 34, 6, 1, false⟩, ⟨7733, 7861, 512, 33, 6, 1, false⟩,
   ⟨7861, 7989, 512, 33, 5, 1, false⟩, ⟨7989, 8117, 512, 33, 5, 1, false⟩,
   ⟨8117, 8373, 512, 33, 7, 1, false⟩, ⟨8373, 8629, 512, 32, 7, 1, false⟩]
def pcp051_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨8629, 8885, 512, 32, 6, 1, false⟩, ⟨8885, 9141, 512, 31, 6, 1, false⟩,
   ⟨9141, 9397, 512, 31, 5, 1, false⟩, ⟨9397, 9653, 512, 30, 5, 1, false⟩,
   ⟨9653, 9909, 512, 30, 5, 1, false⟩, ⟨9909, 10165, 512, 29, 5, 1, false⟩,
   ⟨10165, 10677, 512, 29, 7, 1, false⟩, ⟨10677, 11189, 512, 28, 6, 1, false⟩,
   ⟨11189, 11701, 512, 27, 6, 1, false⟩, ⟨11701, 12213, 512, 26, 6, 0, false⟩,
   ⟨12213, 12725, 512, 25, 5, 0, false⟩, ⟨12725, 13237, 512, 24, 5, 0, false⟩,
   ⟨13237, 13749, 512, 23, 5, 0, false⟩, ⟨13749, 14261, 512, 22, 5, 0, false⟩,
   ⟨14261, 14773, 512, 21, 4, 0, false⟩, ⟨14773, 15797, 512, 20, 7, 1, false⟩,
   ⟨15797, 16821, 512, 18, 6, 0, false⟩, ⟨16821, 17845, 512, 16, 5, 0, false⟩,
   ⟨17845, 18869, 512, 14, 5, 0, false⟩, ⟨18869, 19893, 512, 12, 5, 0, false⟩,
   ⟨19893, 20917, 512, 10, 5, 0, false⟩, ⟨20917, 21941, 512, 8, 5, 0, false⟩,
   ⟨21941, 22965, 512, 6, 4, 0, false⟩, ⟨22965, 24576, 512, 4, 4, 0, false⟩]
def pcp051_od8_s1_boxes : List OddFastBox :=
  pcp051_od8_s1_boxes_c0 ++ pcp051_od8_s1_boxes_c1
private theorem pcp051_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 8 48 1 24576 512
      8629 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 8 48 1 24576 512
      5227 512 (pcp051_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_59 <|
  hr
private theorem pcp051_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 8 48 1 24576 512
      8629 512 pcp051_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od8_s1_83 <|
  checkOddSegFast_nil (by decide)
theorem pcp051_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 8 48 1 24576 512
      5227 512 pcp051_od8_s1_boxes = true :=
  pcp051_od8_s1_ok_s0 <|
  pcp051_od8_s1_ok_last

theorem pcp051_od8_s1 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 8
        5227 512 24576 512) :=
  pcp051_oddSeg 8 5227 512 (by decide) 24576 512 (by decide)
    pcp051_od8_s1_boxes rfl pcp051_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
