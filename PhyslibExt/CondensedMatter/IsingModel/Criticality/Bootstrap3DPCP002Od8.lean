/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od8_s0_0 :
    pcp002_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_1 :
    pcp002_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_2 :
    pcp002_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_3 :
    pcp002_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_4 :
    pcp002_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_5 :
    pcp002_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_6 :
    pcp002_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_7 :
    pcp002_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_8 :
    pcp002_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_9 :
    pcp002_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_10 :
    pcp002_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_11 :
    pcp002_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_12 :
    pcp002_odBoxOk 8
      ⟨318, 319, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_13 :
    pcp002_odBoxOk 8
      ⟨319, 320, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_14 :
    pcp002_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_15 :
    pcp002_odBoxOk 8
      ⟨642, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_16 :
    pcp002_odBoxOk 8
      ⟨643, 644, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_17 :
    pcp002_odBoxOk 8
      ⟨644, 645, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_18 :
    pcp002_odBoxOk 8
      ⟨645, 646, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_19 :
    pcp002_odBoxOk 8
      ⟨1292, 1293, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_20 :
    pcp002_odBoxOk 8
      ⟨1293, 1294, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_21 :
    pcp002_odBoxOk 8
      ⟨1294, 1295, 128, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s0_22 :
    pcp002_odBoxOk 8
      ⟨2590, 2591, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
def pcp002_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 9, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 10, 1, false⟩, ⟨319, 320, 32, 39, 10, 1, false⟩,
   ⟨320, 321, 32, 38, 11, 1, false⟩, ⟨642, 643, 64, 38, 10, 1, false⟩,
   ⟨643, 644, 64, 38, 11, 1, false⟩, ⟨644, 645, 64, 38, 11, 1, false⟩,
   ⟨645, 646, 64, 38, 12, 1, false⟩, ⟨1292, 1293, 128, 38, 12, 1, false⟩,
   ⟨1293, 1294, 128, 38, 12, 1, false⟩, ⟨1294, 1295, 128, 38, 14, 1, false⟩,
   ⟨2590, 2591, 256, 44, 15, 1, false⟩]
theorem pcp002_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 8 48 1 2591 256 72 8 pcp002_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od8_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 8
        72 8 2591 256) :=
  pcp002_oddSeg 8 72 8 (by decide) 2591 256 (by decide)
    pcp002_od8_s0_boxes rfl pcp002_od8_s0_ok

theorem pcp002_od8_s1_0 :
    pcp002_odBoxOk 8
      ⟨2603, 2605, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_1 :
    pcp002_odBoxOk 8
      ⟨2605, 2609, 256, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_2 :
    pcp002_odBoxOk 8
      ⟨2609, 2613, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_3 :
    pcp002_odBoxOk 8
      ⟨2613, 2617, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_4 :
    pcp002_odBoxOk 8
      ⟨2617, 2621, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_5 :
    pcp002_odBoxOk 8
      ⟨2621, 2629, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_6 :
    pcp002_odBoxOk 8
      ⟨2629, 2637, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_7 :
    pcp002_odBoxOk 8
      ⟨2637, 2645, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_8 :
    pcp002_odBoxOk 8
      ⟨2645, 2653, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_9 :
    pcp002_odBoxOk 8
      ⟨2653, 2661, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_10 :
    pcp002_odBoxOk 8
      ⟨2661, 2677, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_11 :
    pcp002_odBoxOk 8
      ⟨2677, 2693, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_12 :
    pcp002_odBoxOk 8
      ⟨2693, 2709, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_13 :
    pcp002_odBoxOk 8
      ⟨2709, 2725, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_14 :
    pcp002_odBoxOk 8
      ⟨2725, 2741, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_15 :
    pcp002_odBoxOk 8
      ⟨2741, 2757, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_16 :
    pcp002_odBoxOk 8
      ⟨2757, 2773, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_17 :
    pcp002_odBoxOk 8
      ⟨2773, 2789, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_18 :
    pcp002_odBoxOk 8
      ⟨2789, 2805, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_19 :
    pcp002_odBoxOk 8
      ⟨2805, 2821, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_20 :
    pcp002_odBoxOk 8
      ⟨2821, 2837, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_21 :
    pcp002_odBoxOk 8
      ⟨2837, 2869, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_22 :
    pcp002_odBoxOk 8
      ⟨2869, 2901, 256, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_23 :
    pcp002_odBoxOk 8
      ⟨2901, 2933, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_24 :
    pcp002_odBoxOk 8
      ⟨2933, 2965, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_25 :
    pcp002_odBoxOk 8
      ⟨2965, 2997, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_26 :
    pcp002_odBoxOk 8
      ⟨2997, 3029, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_27 :
    pcp002_odBoxOk 8
      ⟨3029, 3061, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_28 :
    pcp002_odBoxOk 8
      ⟨3061, 3093, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_29 :
    pcp002_odBoxOk 8
      ⟨3093, 3125, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_30 :
    pcp002_odBoxOk 8
      ⟨3125, 3157, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_31 :
    pcp002_odBoxOk 8
      ⟨3157, 3189, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_32 :
    pcp002_odBoxOk 8
      ⟨3189, 3221, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_33 :
    pcp002_odBoxOk 8
      ⟨3221, 3253, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_34 :
    pcp002_odBoxOk 8
      ⟨3253, 3285, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_35 :
    pcp002_odBoxOk 8
      ⟨3285, 3317, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_36 :
    pcp002_odBoxOk 8
      ⟨3317, 3349, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_37 :
    pcp002_odBoxOk 8
      ⟨3349, 3381, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_38 :
    pcp002_odBoxOk 8
      ⟨3381, 3413, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_39 :
    pcp002_odBoxOk 8
      ⟨3413, 3445, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_40 :
    pcp002_odBoxOk 8
      ⟨3445, 3477, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_41 :
    pcp002_odBoxOk 8
      ⟨3477, 3509, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_42 :
    pcp002_odBoxOk 8
      ⟨3509, 3541, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_43 :
    pcp002_odBoxOk 8
      ⟨3541, 3573, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_44 :
    pcp002_odBoxOk 8
      ⟨3573, 3605, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_45 :
    pcp002_odBoxOk 8
      ⟨3605, 3637, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_46 :
    pcp002_odBoxOk 8
      ⟨3637, 3669, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_47 :
    pcp002_odBoxOk 8
      ⟨3669, 3701, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_48 :
    pcp002_odBoxOk 8
      ⟨3701, 3765, 256, 34, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_49 :
    pcp002_odBoxOk 8
      ⟨3765, 3829, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_50 :
    pcp002_odBoxOk 8
      ⟨3829, 3893, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_51 :
    pcp002_odBoxOk 8
      ⟨3893, 3957, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_52 :
    pcp002_odBoxOk 8
      ⟨3957, 4021, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_53 :
    pcp002_odBoxOk 8
      ⟨4021, 4085, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_54 :
    pcp002_odBoxOk 8
      ⟨4085, 4149, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_55 :
    pcp002_odBoxOk 8
      ⟨4149, 4213, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_56 :
    pcp002_odBoxOk 8
      ⟨4213, 4277, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_57 :
    pcp002_odBoxOk 8
      ⟨4277, 4341, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_58 :
    pcp002_odBoxOk 8
      ⟨4341, 4405, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_59 :
    pcp002_odBoxOk 8
      ⟨4405, 4469, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_60 :
    pcp002_odBoxOk 8
      ⟨4469, 4533, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_61 :
    pcp002_odBoxOk 8
      ⟨4533, 4661, 256, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_62 :
    pcp002_odBoxOk 8
      ⟨4661, 4789, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_63 :
    pcp002_odBoxOk 8
      ⟨4789, 4917, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_64 :
    pcp002_odBoxOk 8
      ⟨4917, 5045, 256, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_65 :
    pcp002_odBoxOk 8
      ⟨5045, 5173, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_66 :
    pcp002_odBoxOk 8
      ⟨5173, 5301, 256, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_67 :
    pcp002_odBoxOk 8
      ⟨5301, 5429, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_68 :
    pcp002_odBoxOk 8
      ⟨5429, 5557, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_69 :
    pcp002_odBoxOk 8
      ⟨5557, 5685, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_70 :
    pcp002_odBoxOk 8
      ⟨5685, 5813, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_71 :
    pcp002_odBoxOk 8
      ⟨5813, 5941, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_72 :
    pcp002_odBoxOk 8
      ⟨5941, 6069, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_73 :
    pcp002_odBoxOk 8
      ⟨6069, 6197, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_74 :
    pcp002_odBoxOk 8
      ⟨6197, 6453, 256, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_75 :
    pcp002_odBoxOk 8
      ⟨6453, 6709, 256, 23, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_76 :
    pcp002_odBoxOk 8
      ⟨6709, 6965, 256, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_77 :
    pcp002_odBoxOk 8
      ⟨6965, 7221, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_78 :
    pcp002_odBoxOk 8
      ⟨7221, 7477, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_79 :
    pcp002_odBoxOk 8
      ⟨7477, 7733, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_80 :
    pcp002_odBoxOk 8
      ⟨7733, 7989, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_81 :
    pcp002_odBoxOk 8
      ⟨7989, 8245, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_82 :
    pcp002_odBoxOk 8
      ⟨8245, 8501, 256, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_83 :
    pcp002_odBoxOk 8
      ⟨8501, 8757, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_84 :
    pcp002_odBoxOk 8
      ⟨8757, 9013, 256, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_85 :
    pcp002_odBoxOk 8
      ⟨9013, 9269, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_86 :
    pcp002_odBoxOk 8
      ⟨9269, 9525, 256, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_87 :
    pcp002_odBoxOk 8
      ⟨9525, 9781, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_88 :
    pcp002_odBoxOk 8
      ⟨9781, 10037, 256, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_89 :
    pcp002_odBoxOk 8
      ⟨10037, 10293, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_90 :
    pcp002_odBoxOk 8
      ⟨10293, 10805, 256, 8, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_91 :
    pcp002_odBoxOk 8
      ⟨10805, 11317, 256, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_92 :
    pcp002_odBoxOk 8
      ⟨22634, 23605, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od8_s1_93 :
    pcp002_odBoxOk 8
      ⟨23605, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨2603, 2605, 256, 38, 13, 1, false⟩, ⟨2605, 2609, 256, 38, 14, 1, false⟩,
   ⟨2609, 2613, 256, 38, 12, 1, false⟩, ⟨2613, 2617, 256, 38, 11, 1, false⟩,
   ⟨2617, 2621, 256, 38, 11, 1, false⟩, ⟨2621, 2629, 256, 38, 12, 1, false⟩,
   ⟨2629, 2637, 256, 38, 11, 1, false⟩, ⟨2637, 2645, 256, 38, 10, 1, false⟩,
   ⟨2645, 2653, 256, 38, 9, 1, false⟩, ⟨2653, 2661, 256, 38, 9, 1, false⟩,
   ⟨2661, 2677, 256, 38, 12, 1, false⟩, ⟨2677, 2693, 256, 38, 10, 1, false⟩,
   ⟨2693, 2709, 256, 38, 9, 1, false⟩, ⟨2709, 2725, 256, 38, 9, 1, false⟩,
   ⟨2725, 2741, 256, 38, 8, 1, false⟩, ⟨2741, 2757, 256, 38, 8, 1, false⟩,
   ⟨2757, 2773, 256, 38, 8, 1, false⟩, ⟨2773, 2789, 256, 38, 8, 1, false⟩,
   ⟨2789, 2805, 256, 38, 8, 1, false⟩, ⟨2805, 2821, 256, 38, 7, 1, false⟩,
   ⟨2821, 2837, 256, 37, 7, 1, false⟩, ⟨2837, 2869, 256, 37, 10, 1, false⟩,
   ⟨2869, 2901, 256, 37, 9, 1, false⟩, ⟨2901, 2933, 256, 37, 8, 1, false⟩,
   ⟨2933, 2965, 256, 37, 8, 1, false⟩, ⟨2965, 2997, 256, 37, 8, 1, false⟩,
   ⟨2997, 3029, 256, 37, 8, 1, false⟩, ⟨3029, 3061, 256, 37, 8, 1, false⟩,
   ⟨3061, 3093, 256, 37, 7, 1, false⟩, ⟨3093, 3125, 256, 36, 7, 1, false⟩,
   ⟨3125, 3157, 256, 36, 7, 1, false⟩, ⟨3157, 3189, 256, 36, 7, 1, false⟩,
   ⟨3189, 3221, 256, 36, 7, 1, false⟩, ⟨3221, 3253, 256, 36, 7, 1, false⟩,
   ⟨3253, 3285, 256, 36, 7, 1, false⟩, ⟨3285, 3317, 256, 36, 7, 1, false⟩,
   ⟨3317, 3349, 256, 36, 7, 1, false⟩, ⟨3349, 3381, 256, 35, 7, 1, false⟩,
   ⟨3381, 3413, 256, 35, 7, 1, false⟩, ⟨3413, 3445, 256, 35, 7, 1, false⟩,
   ⟨3445, 3477, 256, 35, 7, 1, false⟩, ⟨3477, 3509, 256, 35, 7, 1, false⟩,
   ⟨3509, 3541, 256, 35, 6, 1, false⟩, ⟨3541, 3573, 256, 35, 6, 1, false⟩,
   ⟨3573, 3605, 256, 35, 6, 1, false⟩, ⟨3605, 3637, 256, 34, 6, 1, false⟩,
   ⟨3637, 3669, 256, 34, 6, 1, false⟩, ⟨3669, 3701, 256, 34, 6, 1, false⟩,
   ⟨3701, 3765, 256, 34, 9, 1, false⟩, ⟨3765, 3829, 256, 34, 7, 1, false⟩,
   ⟨3829, 3893, 256, 34, 7, 1, false⟩, ⟨3893, 3957, 256, 33, 7, 1, false⟩,
   ⟨3957, 4021, 256, 33, 6, 1, false⟩, ⟨4021, 4085, 256, 33, 6, 1, false⟩,
   ⟨4085, 4149, 256, 33, 6, 1, false⟩, ⟨4149, 4213, 256, 32, 6, 1, false⟩,
   ⟨4213, 4277, 256, 32, 5, 1, false⟩, ⟨4277, 4341, 256, 32, 5, 1, false⟩,
   ⟨4341, 4405, 256, 32, 5, 1, false⟩, ⟨4405, 4469, 256, 31, 5, 1, false⟩]
def pcp002_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨4469, 4533, 256, 31, 5, 1, false⟩, ⟨4533, 4661, 256, 31, 7, 1, false⟩,
   ⟨4661, 4789, 256, 30, 6, 1, false⟩, ⟨4789, 4917, 256, 30, 6, 1, false⟩,
   ⟨4917, 5045, 256, 29, 6, 1, false⟩, ⟨5045, 5173, 256, 29, 5, 1, false⟩,
   ⟨5173, 5301, 256, 28, 7, 0, false⟩, ⟨5301, 5429, 256, 28, 6, 0, false⟩,
   ⟨5429, 5557, 256, 27, 5, 0, false⟩, ⟨5557, 5685, 256, 27, 5, 0, false⟩,
   ⟨5685, 5813, 256, 26, 5, 0, false⟩, ⟨5813, 5941, 256, 26, 5, 0, false⟩,
   ⟨5941, 6069, 256, 25, 5, 0, false⟩, ⟨6069, 6197, 256, 25, 5, 0, false⟩,
   ⟨6197, 6453, 256, 24, 7, 1, false⟩, ⟨6453, 6709, 256, 23, 8, 0, false⟩,
   ⟨6709, 6965, 256, 22, 6, 0, false⟩, ⟨6965, 7221, 256, 21, 5, 0, false⟩,
   ⟨7221, 7477, 256, 20, 5, 0, false⟩, ⟨7477, 7733, 256, 19, 5, 0, false⟩,
   ⟨7733, 7989, 256, 18, 5, 0, false⟩, ⟨7989, 8245, 256, 17, 5, 0, false⟩,
   ⟨8245, 8501, 256, 16, 5, 0, false⟩, ⟨8501, 8757, 256, 15, 5, 0, false⟩,
   ⟨8757, 9013, 256, 14, 5, 0, false⟩, ⟨9013, 9269, 256, 13, 5, 0, false⟩,
   ⟨9269, 9525, 256, 12, 4, 0, false⟩, ⟨9525, 9781, 256, 11, 4, 0, false⟩,
   ⟨9781, 10037, 256, 10, 4, 0, false⟩, ⟨10037, 10293, 256, 9, 4, 0, false⟩,
   ⟨10293, 10805, 256, 8, 7, 0, false⟩, ⟨10805, 11317, 256, 6, 5, 0, false⟩,
   ⟨22634, 23605, 512, 4, 4, 0, false⟩, ⟨23605, 24576, 512, 2, 2, 0, false⟩]
def pcp002_od8_s1_boxes : List OddFastBox :=
  pcp002_od8_s1_boxes_c0 ++ pcp002_od8_s1_boxes_c1
private theorem pcp002_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 8 48 1 24576 512
      4469 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 8 48 1 24576 512
      2603 256 (pcp002_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_59 <|
  hr
private theorem pcp002_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 8 48 1 24576 512
      4469 256 pcp002_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od8_s1_93 <|
  checkOddSegFast_nil (by decide)
theorem pcp002_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 8 48 1 24576 512
      2603 256 pcp002_od8_s1_boxes = true :=
  pcp002_od8_s1_ok_s0 <|
  pcp002_od8_s1_ok_last

theorem pcp002_od8_s1 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 8
        2603 256 24576 512) :=
  pcp002_oddSeg 8 2603 256 (by decide) 24576 512 (by decide)
    pcp002_od8_s1_boxes rfl pcp002_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
