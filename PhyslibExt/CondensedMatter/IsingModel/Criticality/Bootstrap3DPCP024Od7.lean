/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP024Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,5177/10000]x[1397/1000,699/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp024_od7_s0_0 :
    pcp024_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_1 :
    pcp024_odBoxOk 7
      ⟨129, 131, 16, 40, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_2 :
    pcp024_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_3 :
    pcp024_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_4 :
    pcp024_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_5 :
    pcp024_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_6 :
    pcp024_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_7 :
    pcp024_odBoxOk 7
      ⟨136, 137, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_8 :
    pcp024_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_9 :
    pcp024_odBoxOk 7
      ⟨275, 276, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_10 :
    pcp024_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_11 :
    pcp024_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_12 :
    pcp024_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_13 :
    pcp024_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_14 :
    pcp024_odBoxOk 7
      ⟨560, 561, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_15 :
    pcp024_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_16 :
    pcp024_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_17 :
    pcp024_odBoxOk 7
      ⟨563, 564, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_18 :
    pcp024_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_19 :
    pcp024_odBoxOk 7
      ⟨1129, 1130, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_20 :
    pcp024_odBoxOk 7
      ⟨1130, 1131, 128, 40, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_21 :
    pcp024_odBoxOk 7
      ⟨2262, 2263, 256, 46, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s0_22 :
    pcp024_odBoxOk 7
      ⟨4526, 4527, 512, 46, 18, 2, false⟩ = true := by
  decide +kernel
def pcp024_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 9, 1, true⟩, ⟨129, 131, 16, 40, 14, 1, true⟩,
   ⟨131, 132, 16, 40, 8, 1, true⟩, ⟨132, 133, 16, 40, 8, 1, true⟩, ⟨133, 134, 16, 40, 9, 1, true⟩,
   ⟨134, 135, 16, 40, 9, 1, true⟩, ⟨135, 136, 16, 40, 9, 1, true⟩,
   ⟨136, 137, 16, 40, 12, 1, false⟩, ⟨274, 275, 32, 40, 9, 1, false⟩,
   ⟨275, 276, 32, 40, 9, 1, false⟩, ⟨276, 277, 32, 40, 10, 1, false⟩,
   ⟨277, 278, 32, 40, 10, 1, false⟩, ⟨278, 279, 32, 40, 10, 1, false⟩,
   ⟨279, 280, 32, 40, 12, 1, false⟩, ⟨560, 561, 64, 40, 10, 1, false⟩,
   ⟨561, 562, 64, 40, 11, 1, false⟩, ⟨562, 563, 64, 40, 12, 1, false⟩,
   ⟨563, 564, 64, 40, 13, 1, false⟩, ⟨1128, 1129, 128, 40, 12, 1, false⟩,
   ⟨1129, 1130, 128, 40, 13, 1, false⟩, ⟨1130, 1131, 128, 40, 17, 2, false⟩,
   ⟨2262, 2263, 256, 46, 16, 1, false⟩, ⟨4526, 4527, 512, 46, 18, 2, false⟩]
theorem pcp024_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 7 48 1 4527 512 128 16 pcp024_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od7_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 7
        128 16 4527 512) :=
  pcp024_oddSeg 7 128 16 (by decide) 4527 512 (by decide)
    pcp024_od7_s0_boxes rfl pcp024_od7_s0_ok

theorem pcp024_od7_s1_0 :
    pcp024_odBoxOk 7
      ⟨4535, 4537, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_1 :
    pcp024_odBoxOk 7
      ⟨4537, 4541, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_2 :
    pcp024_odBoxOk 7
      ⟨4541, 4549, 512, 40, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_3 :
    pcp024_odBoxOk 7
      ⟨4549, 4557, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_4 :
    pcp024_odBoxOk 7
      ⟨4557, 4565, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_5 :
    pcp024_odBoxOk 7
      ⟨4565, 4581, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_6 :
    pcp024_odBoxOk 7
      ⟨4581, 4597, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_7 :
    pcp024_odBoxOk 7
      ⟨4597, 4613, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_8 :
    pcp024_odBoxOk 7
      ⟨4613, 4629, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_9 :
    pcp024_odBoxOk 7
      ⟨4629, 4661, 512, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_10 :
    pcp024_odBoxOk 7
      ⟨4661, 4693, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_11 :
    pcp024_odBoxOk 7
      ⟨4693, 4725, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_12 :
    pcp024_odBoxOk 7
      ⟨4725, 4757, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_13 :
    pcp024_odBoxOk 7
      ⟨4757, 4789, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_14 :
    pcp024_odBoxOk 7
      ⟨4789, 4821, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_15 :
    pcp024_odBoxOk 7
      ⟨4821, 4885, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_16 :
    pcp024_odBoxOk 7
      ⟨4885, 4949, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_17 :
    pcp024_odBoxOk 7
      ⟨4949, 5013, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_18 :
    pcp024_odBoxOk 7
      ⟨5013, 5077, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_19 :
    pcp024_odBoxOk 7
      ⟨5077, 5141, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_20 :
    pcp024_odBoxOk 7
      ⟨5141, 5205, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_21 :
    pcp024_odBoxOk 7
      ⟨5205, 5269, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_22 :
    pcp024_odBoxOk 7
      ⟨5269, 5397, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_23 :
    pcp024_odBoxOk 7
      ⟨5397, 5525, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_24 :
    pcp024_odBoxOk 7
      ⟨5525, 5653, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_25 :
    pcp024_odBoxOk 7
      ⟨5653, 5781, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_26 :
    pcp024_odBoxOk 7
      ⟨5781, 5909, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_27 :
    pcp024_odBoxOk 7
      ⟨5909, 6037, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_28 :
    pcp024_odBoxOk 7
      ⟨6037, 6165, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_29 :
    pcp024_odBoxOk 7
      ⟨6165, 6293, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_30 :
    pcp024_odBoxOk 7
      ⟨6293, 6421, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_31 :
    pcp024_odBoxOk 7
      ⟨6421, 6549, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_32 :
    pcp024_odBoxOk 7
      ⟨6549, 6677, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_33 :
    pcp024_odBoxOk 7
      ⟨6677, 6805, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_34 :
    pcp024_odBoxOk 7
      ⟨6805, 7061, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_35 :
    pcp024_odBoxOk 7
      ⟨7061, 7317, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_36 :
    pcp024_odBoxOk 7
      ⟨7317, 7573, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_37 :
    pcp024_odBoxOk 7
      ⟨7573, 7829, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_38 :
    pcp024_odBoxOk 7
      ⟨7829, 8085, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_39 :
    pcp024_odBoxOk 7
      ⟨8085, 8341, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_40 :
    pcp024_odBoxOk 7
      ⟨8341, 8597, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_41 :
    pcp024_odBoxOk 7
      ⟨8597, 8853, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_42 :
    pcp024_odBoxOk 7
      ⟨8853, 9109, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_43 :
    pcp024_odBoxOk 7
      ⟨9109, 9365, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_44 :
    pcp024_odBoxOk 7
      ⟨9365, 9621, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_45 :
    pcp024_odBoxOk 7
      ⟨9621, 9877, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_46 :
    pcp024_odBoxOk 7
      ⟨9877, 10133, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_47 :
    pcp024_odBoxOk 7
      ⟨10133, 10389, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_48 :
    pcp024_odBoxOk 7
      ⟨10389, 10645, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_49 :
    pcp024_odBoxOk 7
      ⟨10645, 11157, 512, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_50 :
    pcp024_odBoxOk 7
      ⟨11157, 11669, 512, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_51 :
    pcp024_odBoxOk 7
      ⟨11669, 12181, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_52 :
    pcp024_odBoxOk 7
      ⟨12181, 12693, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_53 :
    pcp024_odBoxOk 7
      ⟨12693, 13205, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_54 :
    pcp024_odBoxOk 7
      ⟨13205, 13717, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_55 :
    pcp024_odBoxOk 7
      ⟨13717, 14229, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_56 :
    pcp024_odBoxOk 7
      ⟨14229, 14741, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_57 :
    pcp024_odBoxOk 7
      ⟨14741, 15253, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_58 :
    pcp024_odBoxOk 7
      ⟨15253, 15765, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_59 :
    pcp024_odBoxOk 7
      ⟨15765, 16277, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_60 :
    pcp024_odBoxOk 7
      ⟨16277, 16789, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_61 :
    pcp024_odBoxOk 7
      ⟨16789, 17301, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_62 :
    pcp024_odBoxOk 7
      ⟨17301, 17813, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_63 :
    pcp024_odBoxOk 7
      ⟨17813, 18325, 512, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_64 :
    pcp024_odBoxOk 7
      ⟨18325, 19349, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_65 :
    pcp024_odBoxOk 7
      ⟨19349, 20373, 512, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_66 :
    pcp024_odBoxOk 7
      ⟨20373, 21397, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_67 :
    pcp024_odBoxOk 7
      ⟨21397, 22421, 512, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_68 :
    pcp024_odBoxOk 7
      ⟨22421, 23445, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od7_s1_69 :
    pcp024_odBoxOk 7
      ⟨23445, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp024_od7_s1_boxes : List OddFastBox :=
  [⟨4535, 4537, 512, 46, 13, 1, false⟩, ⟨4537, 4541, 512, 40, 13, 1, false⟩,
   ⟨4541, 4549, 512, 40, 16, 1, false⟩, ⟨4549, 4557, 512, 40, 12, 1, false⟩,
   ⟨4557, 4565, 512, 40, 11, 1, false⟩, ⟨4565, 4581, 512, 40, 13, 1, false⟩,
   ⟨4581, 4597, 512, 40, 11, 1, false⟩, ⟨4597, 4613, 512, 40, 10, 1, false⟩,
   ⟨4613, 4629, 512, 39, 10, 1, false⟩, ⟨4629, 4661, 512, 39, 12, 1, false⟩,
   ⟨4661, 4693, 512, 39, 10, 1, false⟩, ⟨4693, 4725, 512, 39, 9, 1, false⟩,
   ⟨4725, 4757, 512, 39, 8, 1, false⟩, ⟨4757, 4789, 512, 39, 8, 1, false⟩,
   ⟨4789, 4821, 512, 39, 8, 1, false⟩, ⟨4821, 4885, 512, 39, 9, 1, false⟩,
   ⟨4885, 4949, 512, 39, 8, 1, false⟩, ⟨4949, 5013, 512, 39, 8, 1, false⟩,
   ⟨5013, 5077, 512, 39, 7, 1, false⟩, ⟨5077, 5141, 512, 39, 7, 1, false⟩,
   ⟨5141, 5205, 512, 38, 7, 1, false⟩, ⟨5205, 5269, 512, 38, 7, 1, false⟩,
   ⟨5269, 5397, 512, 38, 10, 1, false⟩, ⟨5397, 5525, 512, 38, 8, 1, false⟩,
   ⟨5525, 5653, 512, 38, 7, 1, false⟩, ⟨5653, 5781, 512, 37, 7, 1, false⟩,
   ⟨5781, 5909, 512, 37, 6, 1, false⟩, ⟨5909, 6037, 512, 37, 6, 1, false⟩,
   ⟨6037, 6165, 512, 37, 6, 1, false⟩, ⟨6165, 6293, 512, 36, 6, 1, false⟩,
   ⟨6293, 6421, 512, 36, 6, 1, false⟩, ⟨6421, 6549, 512, 36, 5, 1, false⟩,
   ⟨6549, 6677, 512, 36, 5, 1, false⟩, ⟨6677, 6805, 512, 35, 5, 1, false⟩,
   ⟨6805, 7061, 512, 35, 8, 1, false⟩, ⟨7061, 7317, 512, 35, 7, 1, false⟩,
   ⟨7317, 7573, 512, 34, 6, 1, false⟩, ⟨7573, 7829, 512, 34, 6, 1, false⟩,
   ⟨7829, 8085, 512, 33, 7, 0, false⟩, ⟨8085, 8341, 512, 33, 6, 0, false⟩,
   ⟨8341, 8597, 512, 32, 6, 0, false⟩, ⟨8597, 8853, 512, 32, 6, 0, false⟩,
   ⟨8853, 9109, 512, 31, 5, 0, false⟩, ⟨9109, 9365, 512, 31, 5, 0, false⟩,
   ⟨9365, 9621, 512, 30, 5, 0, false⟩, ⟨9621, 9877, 512, 30, 5, 0, false⟩,
   ⟨9877, 10133, 512, 29, 5, 0, false⟩, ⟨10133, 10389, 512, 29, 5, 0, false⟩,
   ⟨10389, 10645, 512, 28, 5, 0, false⟩, ⟨10645, 11157, 512, 28, 8, 1, false⟩,
   ⟨11157, 11669, 512, 27, 7, 0, false⟩, ⟨11669, 12181, 512, 26, 6, 0, false⟩,
   ⟨12181, 12693, 512, 25, 6, 0, false⟩, ⟨12693, 13205, 512, 24, 6, 0, false⟩,
   ⟨13205, 13717, 512, 23, 5, 0, false⟩, ⟨13717, 14229, 512, 22, 5, 0, false⟩,
   ⟨14229, 14741, 512, 21, 5, 0, false⟩, ⟨14741, 15253, 512, 20, 5, 0, false⟩,
   ⟨15253, 15765, 512, 19, 5, 0, false⟩, ⟨15765, 16277, 512, 18, 5, 0, false⟩,
   ⟨16277, 16789, 512, 17, 5, 0, false⟩, ⟨16789, 17301, 512, 16, 5, 0, false⟩,
   ⟨17301, 17813, 512, 15, 5, 0, false⟩, ⟨17813, 18325, 512, 14, 4, 0, false⟩,
   ⟨18325, 19349, 512, 13, 7, 0, false⟩, ⟨19349, 20373, 512, 11, 6, 0, false⟩,
   ⟨20373, 21397, 512, 9, 6, 0, false⟩, ⟨21397, 22421, 512, 7, 6, 0, false⟩,
   ⟨22421, 23445, 512, 5, 5, 0, false⟩, ⟨23445, 24576, 512, 3, 3, 0, false⟩]
theorem pcp024_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 7 48 1 24576 512 4535 512 pcp024_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od7_s1_69 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od7_s1 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 7
        4535 512 24576 512) :=
  pcp024_oddSeg 7 4535 512 (by decide) 24576 512 (by decide)
    pcp024_od7_s1_boxes rfl pcp024_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
