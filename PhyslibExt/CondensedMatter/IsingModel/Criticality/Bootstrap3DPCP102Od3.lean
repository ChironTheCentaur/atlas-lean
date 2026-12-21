/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od3_s0_0 :
    pcp102_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_1 :
    pcp102_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_2 :
    pcp102_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_3 :
    pcp102_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_4 :
    pcp102_odBoxOk 3
      ⟨132, 133, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_5 :
    pcp102_odBoxOk 3
      ⟨133, 134, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_6 :
    pcp102_odBoxOk 3
      ⟨268, 269, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_7 :
    pcp102_odBoxOk 3
      ⟨269, 270, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_8 :
    pcp102_odBoxOk 3
      ⟨270, 271, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_9 :
    pcp102_odBoxOk 3
      ⟨271, 272, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_10 :
    pcp102_odBoxOk 3
      ⟨544, 545, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_11 :
    pcp102_odBoxOk 3
      ⟨1090, 1091, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp102_od3_s0_12 :
    pcp102_odBoxOk 3
      ⟨2182, 2183, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp102_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 14, 1, true⟩,
   ⟨132, 133, 32, 44, 16, 1, true⟩, ⟨133, 134, 32, 44, 15, 4, true⟩,
   ⟨268, 269, 64, 44, 14, 1, true⟩, ⟨269, 270, 64, 44, 15, 1, true⟩,
   ⟨270, 271, 64, 44, 14, 4, true⟩, ⟨271, 272, 64, 44, 16, 4, true⟩,
   ⟨544, 545, 128, 44, 15, 4, true⟩, ⟨1090, 1091, 256, 50, 16, 4, true⟩,
   ⟨2182, 2183, 512, 50, 16, 5, true⟩]
theorem pcp102_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 3 48 1 2183 512 128 32 pcp102_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s0_12 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od3_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 3
        128 32 2183 512) :=
  pcp102_oddSeg 3 128 32 (by decide) 2183 512 (by decide)
    pcp102_od3_s0_boxes rfl pcp102_od3_s0_ok

theorem pcp102_od3_s1_0 :
    pcp102_odBoxOk 3
      ⟨2631, 2633, 512, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_1 :
    pcp102_odBoxOk 3
      ⟨2633, 2637, 512, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_2 :
    pcp102_odBoxOk 3
      ⟨2637, 2645, 512, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_3 :
    pcp102_odBoxOk 3
      ⟨2645, 2653, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_4 :
    pcp102_odBoxOk 3
      ⟨2653, 2661, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_5 :
    pcp102_odBoxOk 3
      ⟨2661, 2669, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_6 :
    pcp102_odBoxOk 3
      ⟨2669, 2677, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_7 :
    pcp102_odBoxOk 3
      ⟨2677, 2693, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_8 :
    pcp102_odBoxOk 3
      ⟨2693, 2709, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_9 :
    pcp102_odBoxOk 3
      ⟨2709, 2725, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_10 :
    pcp102_odBoxOk 3
      ⟨2725, 2741, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_11 :
    pcp102_odBoxOk 3
      ⟨2741, 2757, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_12 :
    pcp102_odBoxOk 3
      ⟨2757, 2773, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_13 :
    pcp102_odBoxOk 3
      ⟨2773, 2789, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_14 :
    pcp102_odBoxOk 3
      ⟨2789, 2821, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_15 :
    pcp102_odBoxOk 3
      ⟨2821, 2853, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_16 :
    pcp102_odBoxOk 3
      ⟨2853, 2885, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_17 :
    pcp102_odBoxOk 3
      ⟨2885, 2917, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_18 :
    pcp102_odBoxOk 3
      ⟨2917, 2949, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_19 :
    pcp102_odBoxOk 3
      ⟨2949, 2981, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_20 :
    pcp102_odBoxOk 3
      ⟨2981, 3013, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_21 :
    pcp102_odBoxOk 3
      ⟨3013, 3045, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_22 :
    pcp102_odBoxOk 3
      ⟨3045, 3109, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_23 :
    pcp102_odBoxOk 3
      ⟨3109, 3173, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_24 :
    pcp102_odBoxOk 3
      ⟨3173, 3237, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_25 :
    pcp102_odBoxOk 3
      ⟨3237, 3301, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_26 :
    pcp102_odBoxOk 3
      ⟨3301, 3365, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_27 :
    pcp102_odBoxOk 3
      ⟨3365, 3429, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_28 :
    pcp102_odBoxOk 3
      ⟨3429, 3493, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_29 :
    pcp102_odBoxOk 3
      ⟨3493, 3557, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_30 :
    pcp102_odBoxOk 3
      ⟨3557, 3685, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_31 :
    pcp102_odBoxOk 3
      ⟨3685, 3813, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_32 :
    pcp102_odBoxOk 3
      ⟨3813, 3941, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_33 :
    pcp102_odBoxOk 3
      ⟨3941, 4069, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_34 :
    pcp102_odBoxOk 3
      ⟨4069, 4197, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_35 :
    pcp102_odBoxOk 3
      ⟨4197, 4325, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_36 :
    pcp102_odBoxOk 3
      ⟨4325, 4453, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_37 :
    pcp102_odBoxOk 3
      ⟨4453, 4581, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_38 :
    pcp102_odBoxOk 3
      ⟨4581, 4709, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_39 :
    pcp102_odBoxOk 3
      ⟨4709, 4965, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_40 :
    pcp102_odBoxOk 3
      ⟨4965, 5221, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_41 :
    pcp102_odBoxOk 3
      ⟨5221, 5477, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_42 :
    pcp102_odBoxOk 3
      ⟨5477, 5733, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_43 :
    pcp102_odBoxOk 3
      ⟨5733, 5989, 512, 37, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_44 :
    pcp102_odBoxOk 3
      ⟨5989, 6245, 512, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_45 :
    pcp102_odBoxOk 3
      ⟨6245, 6501, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_46 :
    pcp102_odBoxOk 3
      ⟨6501, 6757, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_47 :
    pcp102_odBoxOk 3
      ⟨6757, 7013, 512, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_48 :
    pcp102_odBoxOk 3
      ⟨7013, 7525, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_49 :
    pcp102_odBoxOk 3
      ⟨7525, 8037, 512, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_50 :
    pcp102_odBoxOk 3
      ⟨8037, 8549, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_51 :
    pcp102_odBoxOk 3
      ⟨8549, 9061, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_52 :
    pcp102_odBoxOk 3
      ⟨9061, 9573, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_53 :
    pcp102_odBoxOk 3
      ⟨9573, 10085, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_54 :
    pcp102_odBoxOk 3
      ⟨10085, 10597, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_55 :
    pcp102_odBoxOk 3
      ⟨10597, 11109, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_56 :
    pcp102_odBoxOk 3
      ⟨11109, 11621, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_57 :
    pcp102_odBoxOk 3
      ⟨11621, 12645, 512, 26, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_58 :
    pcp102_odBoxOk 3
      ⟨12645, 13669, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_59 :
    pcp102_odBoxOk 3
      ⟨13669, 14693, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_60 :
    pcp102_odBoxOk 3
      ⟨14693, 15717, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_61 :
    pcp102_odBoxOk 3
      ⟨15717, 16741, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_62 :
    pcp102_odBoxOk 3
      ⟨16741, 17765, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_63 :
    pcp102_odBoxOk 3
      ⟨17765, 18789, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_64 :
    pcp102_odBoxOk 3
      ⟨18789, 19813, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_65 :
    pcp102_odBoxOk 3
      ⟨19813, 20837, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_66 :
    pcp102_odBoxOk 3
      ⟨20837, 22885, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od3_s1_67 :
    pcp102_odBoxOk 3
      ⟨22885, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp102_od3_s1_boxes : List OddFastBox :=
  [⟨2631, 2633, 512, 49, 16, 1, false⟩, ⟨2633, 2637, 512, 43, 16, 1, false⟩,
   ⟨2637, 2645, 512, 43, 16, 2, false⟩, ⟨2645, 2653, 512, 43, 14, 1, false⟩,
   ⟨2653, 2661, 512, 43, 13, 1, false⟩, ⟨2661, 2669, 512, 43, 12, 1, false⟩,
   ⟨2669, 2677, 512, 43, 12, 1, false⟩, ⟨2677, 2693, 512, 43, 14, 1, false⟩,
   ⟨2693, 2709, 512, 43, 12, 1, false⟩, ⟨2709, 2725, 512, 43, 12, 1, false⟩,
   ⟨2725, 2741, 512, 43, 12, 1, false⟩, ⟨2741, 2757, 512, 43, 11, 1, false⟩,
   ⟨2757, 2773, 512, 43, 11, 1, false⟩, ⟨2773, 2789, 512, 43, 10, 1, false⟩,
   ⟨2789, 2821, 512, 43, 13, 1, false⟩, ⟨2821, 2853, 512, 43, 11, 1, false⟩,
   ⟨2853, 2885, 512, 43, 10, 1, false⟩, ⟨2885, 2917, 512, 43, 10, 1, false⟩,
   ⟨2917, 2949, 512, 43, 10, 1, false⟩, ⟨2949, 2981, 512, 43, 9, 1, false⟩,
   ⟨2981, 3013, 512, 43, 9, 1, false⟩, ⟨3013, 3045, 512, 43, 8, 1, false⟩,
   ⟨3045, 3109, 512, 43, 11, 1, false⟩, ⟨3109, 3173, 512, 42, 9, 1, false⟩,
   ⟨3173, 3237, 512, 42, 9, 1, false⟩, ⟨3237, 3301, 512, 42, 8, 1, false⟩,
   ⟨3301, 3365, 512, 42, 8, 1, false⟩, ⟨3365, 3429, 512, 42, 7, 1, false⟩,
   ⟨3429, 3493, 512, 42, 7, 1, false⟩, ⟨3493, 3557, 512, 42, 7, 1, false⟩,
   ⟨3557, 3685, 512, 42, 9, 1, false⟩, ⟨3685, 3813, 512, 41, 8, 1, false⟩,
   ⟨3813, 3941, 512, 41, 7, 1, false⟩, ⟨3941, 4069, 512, 41, 7, 1, false⟩,
   ⟨4069, 4197, 512, 41, 6, 1, false⟩, ⟨4197, 4325, 512, 40, 6, 1, false⟩,
   ⟨4325, 4453, 512, 40, 6, 1, false⟩, ⟨4453, 4581, 512, 40, 6, 1, false⟩,
   ⟨4581, 4709, 512, 40, 5, 1, false⟩, ⟨4709, 4965, 512, 39, 8, 1, false⟩,
   ⟨4965, 5221, 512, 39, 7, 1, false⟩, ⟨5221, 5477, 512, 38, 6, 1, false⟩,
   ⟨5477, 5733, 512, 38, 6, 1, false⟩, ⟨5733, 5989, 512, 37, 7, 0, false⟩,
   ⟨5989, 6245, 512, 37, 6, 0, false⟩, ⟨6245, 6501, 512, 36, 5, 0, false⟩,
   ⟨6501, 6757, 512, 36, 5, 0, false⟩, ⟨6757, 7013, 512, 35, 4, 0, false⟩,
   ⟨7013, 7525, 512, 35, 8, 1, false⟩, ⟨7525, 8037, 512, 34, 7, 0, false⟩,
   ⟨8037, 8549, 512, 33, 6, 0, false⟩, ⟨8549, 9061, 512, 32, 5, 0, false⟩,
   ⟨9061, 9573, 512, 31, 5, 0, false⟩, ⟨9573, 10085, 512, 30, 4, 0, false⟩,
   ⟨10085, 10597, 512, 29, 4, 0, false⟩, ⟨10597, 11109, 512, 28, 4, 0, false⟩,
   ⟨11109, 11621, 512, 27, 4, 0, false⟩, ⟨11621, 12645, 512, 26, 8, 0, false⟩,
   ⟨12645, 13669, 512, 24, 6, 0, false⟩, ⟨13669, 14693, 512, 22, 5, 0, false⟩,
   ⟨14693, 15717, 512, 20, 5, 0, false⟩, ⟨15717, 16741, 512, 18, 4, 0, false⟩,
   ⟨16741, 17765, 512, 16, 4, 0, false⟩, ⟨17765, 18789, 512, 14, 4, 0, false⟩,
   ⟨18789, 19813, 512, 12, 4, 0, false⟩, ⟨19813, 20837, 512, 10, 4, 0, false⟩,
   ⟨20837, 22885, 512, 8, 6, 0, false⟩, ⟨22885, 24576, 512, 4, 4, 0, false⟩]
theorem pcp102_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 3 48 1 24576 512 2631 512 pcp102_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od3_s1_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od3_s1 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 3
        2631 512 24576 512) :=
  pcp102_oddSeg 3 2631 512 (by decide) 24576 512 (by decide)
    pcp102_od3_s1_boxes rfl pcp102_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
