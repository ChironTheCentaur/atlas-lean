/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP007Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,5177/10000]x[559/400,2797/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp007_od7_s0_0 :
    pcp007_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_1 :
    pcp007_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_2 :
    pcp007_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_3 :
    pcp007_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_4 :
    pcp007_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_5 :
    pcp007_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_6 :
    pcp007_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_7 :
    pcp007_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_8 :
    pcp007_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_9 :
    pcp007_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_10 :
    pcp007_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_11 :
    pcp007_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_12 :
    pcp007_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_13 :
    pcp007_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_14 :
    pcp007_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_15 :
    pcp007_odBoxOk 7
      ⟨279, 280, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_16 :
    pcp007_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_17 :
    pcp007_odBoxOk 7
      ⟨561, 562, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_18 :
    pcp007_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_19 :
    pcp007_odBoxOk 7
      ⟨563, 564, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_20 :
    pcp007_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_21 :
    pcp007_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_22 :
    pcp007_odBoxOk 7
      ⟨1130, 1131, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_23 :
    pcp007_odBoxOk 7
      ⟨2262, 2263, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_24 :
    pcp007_odBoxOk 7
      ⟨2263, 2264, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_25 :
    pcp007_odBoxOk 7
      ⟨2264, 2265, 256, 46, 20, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s0_26 :
    pcp007_odBoxOk 7
      ⟨4530, 4531, 512, 46, 19, 2, false⟩ = true := by
  decide +kernel
def pcp007_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 9, 1, true⟩, ⟨129, 130, 16, 40, 8, 1, true⟩, ⟨130, 131, 16, 40, 9, 1, true⟩,
   ⟨131, 132, 16, 40, 9, 1, true⟩, ⟨132, 133, 16, 40, 9, 1, true⟩, ⟨133, 134, 16, 40, 9, 1, true⟩,
   ⟨134, 135, 16, 40, 9, 1, true⟩, ⟨135, 136, 16, 40, 10, 1, true⟩,
   ⟨272, 273, 32, 40, 9, 1, false⟩, ⟨273, 274, 32, 40, 9, 1, false⟩,
   ⟨274, 275, 32, 40, 10, 1, false⟩, ⟨275, 276, 32, 40, 10, 1, false⟩,
   ⟨276, 277, 32, 40, 10, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 11, 1, false⟩, ⟨279, 280, 32, 40, 12, 1, false⟩,
   ⟨560, 561, 64, 40, 11, 1, false⟩, ⟨561, 562, 64, 40, 11, 1, false⟩,
   ⟨562, 563, 64, 40, 12, 1, false⟩, ⟨563, 564, 64, 40, 13, 1, false⟩,
   ⟨1128, 1129, 128, 40, 12, 1, false⟩, ⟨1129, 1130, 128, 40, 12, 1, false⟩,
   ⟨1130, 1131, 128, 40, 14, 1, false⟩, ⟨2262, 2263, 256, 46, 13, 1, false⟩,
   ⟨2263, 2264, 256, 46, 14, 1, false⟩, ⟨2264, 2265, 256, 46, 20, 1, false⟩,
   ⟨4530, 4531, 512, 46, 19, 2, false⟩]
theorem pcp007_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 7 48 1 4531 512 128 16 pcp007_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp007_od7_s0 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 7
        128 16 4531 512) :=
  pcp007_oddSeg 7 128 16 (by decide) 4531 512 (by decide)
    pcp007_od7_s0_boxes rfl pcp007_od7_s0_ok

theorem pcp007_od7_s1_0 :
    pcp007_odBoxOk 7
      ⟨4539, 4541, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_1 :
    pcp007_odBoxOk 7
      ⟨4541, 4545, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_2 :
    pcp007_odBoxOk 7
      ⟨4545, 4549, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_3 :
    pcp007_odBoxOk 7
      ⟨4549, 4557, 512, 40, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_4 :
    pcp007_odBoxOk 7
      ⟨4557, 4565, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_5 :
    pcp007_odBoxOk 7
      ⟨4565, 4573, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_6 :
    pcp007_odBoxOk 7
      ⟨4573, 4581, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_7 :
    pcp007_odBoxOk 7
      ⟨4581, 4597, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_8 :
    pcp007_odBoxOk 7
      ⟨4597, 4613, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_9 :
    pcp007_odBoxOk 7
      ⟨4613, 4629, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_10 :
    pcp007_odBoxOk 7
      ⟨4629, 4645, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_11 :
    pcp007_odBoxOk 7
      ⟨4645, 4661, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_12 :
    pcp007_odBoxOk 7
      ⟨4661, 4693, 512, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_13 :
    pcp007_odBoxOk 7
      ⟨4693, 4725, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_14 :
    pcp007_odBoxOk 7
      ⟨4725, 4757, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_15 :
    pcp007_odBoxOk 7
      ⟨4757, 4789, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_16 :
    pcp007_odBoxOk 7
      ⟨4789, 4821, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_17 :
    pcp007_odBoxOk 7
      ⟨4821, 4853, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_18 :
    pcp007_odBoxOk 7
      ⟨4853, 4885, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_19 :
    pcp007_odBoxOk 7
      ⟨4885, 4917, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_20 :
    pcp007_odBoxOk 7
      ⟨4917, 4981, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_21 :
    pcp007_odBoxOk 7
      ⟨4981, 5045, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_22 :
    pcp007_odBoxOk 7
      ⟨5045, 5109, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_23 :
    pcp007_odBoxOk 7
      ⟨5109, 5173, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_24 :
    pcp007_odBoxOk 7
      ⟨5173, 5237, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_25 :
    pcp007_odBoxOk 7
      ⟨5237, 5301, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_26 :
    pcp007_odBoxOk 7
      ⟨5301, 5365, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_27 :
    pcp007_odBoxOk 7
      ⟨5365, 5429, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_28 :
    pcp007_odBoxOk 7
      ⟨5429, 5493, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_29 :
    pcp007_odBoxOk 7
      ⟨5493, 5557, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_30 :
    pcp007_odBoxOk 7
      ⟨5557, 5621, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_31 :
    pcp007_odBoxOk 7
      ⟨5621, 5749, 512, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_32 :
    pcp007_odBoxOk 7
      ⟨5749, 5877, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_33 :
    pcp007_odBoxOk 7
      ⟨5877, 6005, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_34 :
    pcp007_odBoxOk 7
      ⟨6005, 6133, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_35 :
    pcp007_odBoxOk 7
      ⟨6133, 6261, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_36 :
    pcp007_odBoxOk 7
      ⟨6261, 6389, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_37 :
    pcp007_odBoxOk 7
      ⟨6389, 6517, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_38 :
    pcp007_odBoxOk 7
      ⟨6517, 6645, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_39 :
    pcp007_odBoxOk 7
      ⟨6645, 6773, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_40 :
    pcp007_odBoxOk 7
      ⟨6773, 6901, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_41 :
    pcp007_odBoxOk 7
      ⟨6901, 7029, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_42 :
    pcp007_odBoxOk 7
      ⟨7029, 7157, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_43 :
    pcp007_odBoxOk 7
      ⟨7157, 7285, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_44 :
    pcp007_odBoxOk 7
      ⟨7285, 7413, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_45 :
    pcp007_odBoxOk 7
      ⟨7413, 7541, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_46 :
    pcp007_odBoxOk 7
      ⟨7541, 7669, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_47 :
    pcp007_odBoxOk 7
      ⟨7669, 7797, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_48 :
    pcp007_odBoxOk 7
      ⟨7797, 7925, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_49 :
    pcp007_odBoxOk 7
      ⟨7925, 8053, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_50 :
    pcp007_odBoxOk 7
      ⟨8053, 8181, 512, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_51 :
    pcp007_odBoxOk 7
      ⟨8181, 8309, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_52 :
    pcp007_odBoxOk 7
      ⟨8309, 8565, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_53 :
    pcp007_odBoxOk 7
      ⟨8565, 8821, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_54 :
    pcp007_odBoxOk 7
      ⟨8821, 9077, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_55 :
    pcp007_odBoxOk 7
      ⟨9077, 9333, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_56 :
    pcp007_odBoxOk 7
      ⟨9333, 9589, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_57 :
    pcp007_odBoxOk 7
      ⟨9589, 9845, 512, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_58 :
    pcp007_odBoxOk 7
      ⟨9845, 10101, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_59 :
    pcp007_odBoxOk 7
      ⟨10101, 10357, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_60 :
    pcp007_odBoxOk 7
      ⟨10357, 10613, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_61 :
    pcp007_odBoxOk 7
      ⟨10613, 10869, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_62 :
    pcp007_odBoxOk 7
      ⟨10869, 11125, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_63 :
    pcp007_odBoxOk 7
      ⟨11125, 11381, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_64 :
    pcp007_odBoxOk 7
      ⟨11381, 11637, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_65 :
    pcp007_odBoxOk 7
      ⟨11637, 11893, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_66 :
    pcp007_odBoxOk 7
      ⟨11893, 12149, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_67 :
    pcp007_odBoxOk 7
      ⟨12149, 12405, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_68 :
    pcp007_odBoxOk 7
      ⟨12405, 12661, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_69 :
    pcp007_odBoxOk 7
      ⟨12661, 12917, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_70 :
    pcp007_odBoxOk 7
      ⟨12917, 13173, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_71 :
    pcp007_odBoxOk 7
      ⟨13173, 13685, 512, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_72 :
    pcp007_odBoxOk 7
      ⟨13685, 14197, 512, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_73 :
    pcp007_odBoxOk 7
      ⟨14197, 14709, 512, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_74 :
    pcp007_odBoxOk 7
      ⟨14709, 15221, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_75 :
    pcp007_odBoxOk 7
      ⟨15221, 15733, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_76 :
    pcp007_odBoxOk 7
      ⟨15733, 16245, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_77 :
    pcp007_odBoxOk 7
      ⟨16245, 16757, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_78 :
    pcp007_odBoxOk 7
      ⟨16757, 17269, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_79 :
    pcp007_odBoxOk 7
      ⟨17269, 17781, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_80 :
    pcp007_odBoxOk 7
      ⟨17781, 18293, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_81 :
    pcp007_odBoxOk 7
      ⟨18293, 18805, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_82 :
    pcp007_odBoxOk 7
      ⟨18805, 19317, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_83 :
    pcp007_odBoxOk 7
      ⟨19317, 19829, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_84 :
    pcp007_odBoxOk 7
      ⟨19829, 20341, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_85 :
    pcp007_odBoxOk 7
      ⟨20341, 20853, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_86 :
    pcp007_odBoxOk 7
      ⟨20853, 21365, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_87 :
    pcp007_odBoxOk 7
      ⟨21365, 21877, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_88 :
    pcp007_odBoxOk 7
      ⟨21877, 22901, 512, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_89 :
    pcp007_odBoxOk 7
      ⟨45802, 47477, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp007_od7_s1_90 :
    pcp007_odBoxOk 7
      ⟨47477, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp007_od7_s1_boxes_c0 : List OddFastBox :=
  [⟨4539, 4541, 512, 46, 13, 1, false⟩, ⟨4541, 4545, 512, 40, 14, 1, false⟩,
   ⟨4545, 4549, 512, 40, 12, 1, false⟩, ⟨4549, 4557, 512, 40, 15, 1, false⟩,
   ⟨4557, 4565, 512, 40, 12, 1, false⟩, ⟨4565, 4573, 512, 40, 11, 1, false⟩,
   ⟨4573, 4581, 512, 40, 11, 1, false⟩, ⟨4581, 4597, 512, 40, 12, 1, false⟩,
   ⟨4597, 4613, 512, 40, 11, 1, false⟩, ⟨4613, 4629, 512, 39, 10, 1, false⟩,
   ⟨4629, 4645, 512, 39, 10, 1, false⟩, ⟨4645, 4661, 512, 39, 9, 1, false⟩,
   ⟨4661, 4693, 512, 39, 12, 1, false⟩, ⟨4693, 4725, 512, 39, 10, 1, false⟩,
   ⟨4725, 4757, 512, 39, 9, 1, false⟩, ⟨4757, 4789, 512, 39, 9, 1, false⟩,
   ⟨4789, 4821, 512, 39, 8, 1, false⟩, ⟨4821, 4853, 512, 39, 8, 1, false⟩,
   ⟨4853, 4885, 512, 39, 8, 1, false⟩, ⟨4885, 4917, 512, 39, 7, 1, false⟩,
   ⟨4917, 4981, 512, 39, 10, 1, false⟩, ⟨4981, 5045, 512, 39, 8, 1, false⟩,
   ⟨5045, 5109, 512, 39, 8, 1, false⟩, ⟨5109, 5173, 512, 39, 7, 1, false⟩,
   ⟨5173, 5237, 512, 38, 7, 1, false⟩, ⟨5237, 5301, 512, 38, 7, 1, false⟩,
   ⟨5301, 5365, 512, 38, 7, 1, false⟩, ⟨5365, 5429, 512, 38, 7, 1, false⟩,
   ⟨5429, 5493, 512, 38, 6, 1, false⟩, ⟨5493, 5557, 512, 38, 6, 1, false⟩,
   ⟨5557, 5621, 512, 38, 6, 1, false⟩, ⟨5621, 5749, 512, 38, 10, 1, false⟩,
   ⟨5749, 5877, 512, 37, 8, 1, false⟩, ⟨5877, 6005, 512, 37, 7, 1, false⟩,
   ⟨6005, 6133, 512, 37, 7, 1, false⟩, ⟨6133, 6261, 512, 37, 7, 1, false⟩,
   ⟨6261, 6389, 512, 36, 7, 1, false⟩, ⟨6389, 6517, 512, 36, 6, 1, false⟩,
   ⟨6517, 6645, 512, 36, 6, 1, false⟩, ⟨6645, 6773, 512, 36, 6, 1, false⟩,
   ⟨6773, 6901, 512, 35, 6, 1, false⟩, ⟨6901, 7029, 512, 35, 6, 1, false⟩,
   ⟨7029, 7157, 512, 35, 6, 1, false⟩, ⟨7157, 7285, 512, 35, 5, 1, false⟩,
   ⟨7285, 7413, 512, 34, 5, 1, false⟩, ⟨7413, 7541, 512, 34, 5, 1, false⟩,
   ⟨7541, 7669, 512, 34, 5, 1, false⟩, ⟨7669, 7797, 512, 34, 5, 1, false⟩,
   ⟨7797, 7925, 512, 33, 5, 1, false⟩, ⟨7925, 8053, 512, 33, 5, 1, false⟩,
   ⟨8053, 8181, 512, 33, 7, 0, false⟩, ⟨8181, 8309, 512, 33, 6, 0, false⟩,
   ⟨8309, 8565, 512, 32, 8, 1, false⟩, ⟨8565, 8821, 512, 32, 7, 1, false⟩,
   ⟨8821, 9077, 512, 31, 7, 1, false⟩, ⟨9077, 9333, 512, 31, 6, 1, false⟩,
   ⟨9333, 9589, 512, 30, 6, 1, false⟩, ⟨9589, 9845, 512, 30, 7, 0, false⟩,
   ⟨9845, 10101, 512, 29, 6, 0, false⟩, ⟨10101, 10357, 512, 29, 6, 0, false⟩]
def pcp007_od7_s1_boxes_c1 : List OddFastBox :=
  [⟨10357, 10613, 512, 28, 6, 0, false⟩, ⟨10613, 10869, 512, 28, 6, 0, false⟩,
   ⟨10869, 11125, 512, 27, 5, 0, false⟩, ⟨11125, 11381, 512, 27, 5, 0, false⟩,
   ⟨11381, 11637, 512, 26, 5, 0, false⟩, ⟨11637, 11893, 512, 26, 5, 0, false⟩,
   ⟨11893, 12149, 512, 25, 5, 0, false⟩, ⟨12149, 12405, 512, 25, 5, 0, false⟩,
   ⟨12405, 12661, 512, 24, 5, 0, false⟩, ⟨12661, 12917, 512, 24, 5, 0, false⟩,
   ⟨12917, 13173, 512, 23, 5, 0, false⟩, ⟨13173, 13685, 512, 23, 7, 1, false⟩,
   ⟨13685, 14197, 512, 22, 7, 0, false⟩, ⟨14197, 14709, 512, 21, 6, 0, false⟩,
   ⟨14709, 15221, 512, 20, 6, 0, false⟩, ⟨15221, 15733, 512, 19, 6, 0, false⟩,
   ⟨15733, 16245, 512, 18, 5, 0, false⟩, ⟨16245, 16757, 512, 17, 5, 0, false⟩,
   ⟨16757, 17269, 512, 16, 5, 0, false⟩, ⟨17269, 17781, 512, 15, 5, 0, false⟩,
   ⟨17781, 18293, 512, 14, 5, 0, false⟩, ⟨18293, 18805, 512, 13, 5, 0, false⟩,
   ⟨18805, 19317, 512, 12, 5, 0, false⟩, ⟨19317, 19829, 512, 11, 5, 0, false⟩,
   ⟨19829, 20341, 512, 10, 5, 0, false⟩, ⟨20341, 20853, 512, 9, 4, 0, false⟩,
   ⟨20853, 21365, 512, 8, 4, 0, false⟩, ⟨21365, 21877, 512, 7, 4, 0, false⟩,
   ⟨21877, 22901, 512, 6, 6, 1, false⟩, ⟨45802, 47477, 1024, 4, 4, 0, false⟩,
   ⟨47477, 49152, 1024, 2, 2, 0, false⟩]
def pcp007_od7_s1_boxes : List OddFastBox :=
  pcp007_od7_s1_boxes_c0 ++ pcp007_od7_s1_boxes_c1
private theorem pcp007_od7_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 7 48 1 49152 1024
      10357 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 7 48 1 49152 1024
      4539 512 (pcp007_od7_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_59 <|
  hr
private theorem pcp007_od7_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 7 48 1 49152 1024
      10357 512 pcp007_od7_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp007_od7_s1_90 <|
  checkOddSegFast_nil (by decide)
theorem pcp007_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp007_pPos pcp007_pNeg pcp007_pPosCol pcp007_pNegCol
      5170 5177 13975 13985 10000 7 48 1 49152 1024
      4539 512 pcp007_od7_s1_boxes = true :=
  pcp007_od7_s1_ok_s0 <|
  pcp007_od7_s1_ok_last

theorem pcp007_od7_s1 :
    OnRect 5170 5177 13975 13985 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp007_alpha 48 1 7
        4539 512 49152 1024) :=
  pcp007_oddSeg 7 4539 512 (by decide) 49152 1024 (by decide)
    pcp007_od7_s1_boxes rfl pcp007_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
