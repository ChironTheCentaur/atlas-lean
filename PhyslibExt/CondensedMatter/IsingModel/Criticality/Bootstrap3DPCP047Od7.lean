/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_od7_s0_0 :
    pcp047_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_1 :
    pcp047_odBoxOk 7
      ⟨129, 130, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_2 :
    pcp047_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_3 :
    pcp047_odBoxOk 7
      ⟨131, 132, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_4 :
    pcp047_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_5 :
    pcp047_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_6 :
    pcp047_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_7 :
    pcp047_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_8 :
    pcp047_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_9 :
    pcp047_odBoxOk 7
      ⟨137, 138, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_10 :
    pcp047_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_11 :
    pcp047_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_12 :
    pcp047_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_13 :
    pcp047_odBoxOk 7
      ⟨279, 280, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_14 :
    pcp047_odBoxOk 7
      ⟨280, 281, 32, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_15 :
    pcp047_odBoxOk 7
      ⟨562, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_16 :
    pcp047_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_17 :
    pcp047_odBoxOk 7
      ⟨1128, 1129, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_18 :
    pcp047_odBoxOk 7
      ⟨1129, 1130, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_19 :
    pcp047_odBoxOk 7
      ⟨1130, 1131, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_20 :
    pcp047_odBoxOk 7
      ⟨2262, 2263, 256, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_21 :
    pcp047_odBoxOk 7
      ⟨2263, 2264, 256, 46, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s0_22 :
    pcp047_odBoxOk 7
      ⟨4528, 4529, 512, 46, 15, 2, false⟩ = true := by
  decide +kernel
def pcp047_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 8, 1, true⟩, ⟨129, 130, 16, 40, 8, 1, true⟩, ⟨130, 131, 16, 40, 8, 1, true⟩,
   ⟨131, 132, 16, 40, 8, 1, true⟩, ⟨132, 133, 16, 40, 8, 1, true⟩, ⟨133, 134, 16, 40, 8, 1, true⟩,
   ⟨134, 135, 16, 40, 9, 1, true⟩, ⟨135, 136, 16, 40, 9, 1, true⟩,
   ⟨136, 137, 16, 40, 10, 1, false⟩, ⟨137, 138, 16, 40, 13, 1, false⟩,
   ⟨276, 277, 32, 40, 9, 1, false⟩, ⟨277, 278, 32, 40, 10, 1, false⟩,
   ⟨278, 279, 32, 40, 10, 1, false⟩, ⟨279, 280, 32, 40, 11, 1, false⟩,
   ⟨280, 281, 32, 40, 14, 1, false⟩, ⟨562, 563, 64, 40, 11, 1, false⟩,
   ⟨563, 564, 64, 40, 12, 1, false⟩, ⟨1128, 1129, 128, 40, 12, 1, false⟩,
   ⟨1129, 1130, 128, 40, 12, 1, false⟩, ⟨1130, 1131, 128, 40, 13, 1, false⟩,
   ⟨2262, 2263, 256, 46, 13, 1, false⟩, ⟨2263, 2264, 256, 46, 16, 1, false⟩,
   ⟨4528, 4529, 512, 46, 15, 2, false⟩]
theorem pcp047_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 7 48 1 4529 512 128 16 pcp047_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od7_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 7
        128 16 4529 512) :=
  pcp047_oddSeg 7 128 16 (by decide) 4529 512 (by decide)
    pcp047_od7_s0_boxes rfl pcp047_od7_s0_ok

theorem pcp047_od7_s1_0 :
    pcp047_odBoxOk 7
      ⟨4537, 4539, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_1 :
    pcp047_odBoxOk 7
      ⟨4539, 4543, 512, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_2 :
    pcp047_odBoxOk 7
      ⟨4543, 4547, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_3 :
    pcp047_odBoxOk 7
      ⟨4547, 4555, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_4 :
    pcp047_odBoxOk 7
      ⟨4555, 4563, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_5 :
    pcp047_odBoxOk 7
      ⟨4563, 4571, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_6 :
    pcp047_odBoxOk 7
      ⟨4571, 4587, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_7 :
    pcp047_odBoxOk 7
      ⟨4587, 4603, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_8 :
    pcp047_odBoxOk 7
      ⟨4603, 4619, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_9 :
    pcp047_odBoxOk 7
      ⟨4619, 4635, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_10 :
    pcp047_odBoxOk 7
      ⟨4635, 4667, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_11 :
    pcp047_odBoxOk 7
      ⟨4667, 4699, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_12 :
    pcp047_odBoxOk 7
      ⟨4699, 4731, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_13 :
    pcp047_odBoxOk 7
      ⟨4731, 4763, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_14 :
    pcp047_odBoxOk 7
      ⟨4763, 4795, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_15 :
    pcp047_odBoxOk 7
      ⟨4795, 4859, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_16 :
    pcp047_odBoxOk 7
      ⟨4859, 4923, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_17 :
    pcp047_odBoxOk 7
      ⟨4923, 4987, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_18 :
    pcp047_odBoxOk 7
      ⟨4987, 5051, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_19 :
    pcp047_odBoxOk 7
      ⟨5051, 5115, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_20 :
    pcp047_odBoxOk 7
      ⟨5115, 5179, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_21 :
    pcp047_odBoxOk 7
      ⟨5179, 5243, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_22 :
    pcp047_odBoxOk 7
      ⟨5243, 5371, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_23 :
    pcp047_odBoxOk 7
      ⟨5371, 5499, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_24 :
    pcp047_odBoxOk 7
      ⟨5499, 5627, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_25 :
    pcp047_odBoxOk 7
      ⟨5627, 5755, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_26 :
    pcp047_odBoxOk 7
      ⟨5755, 5883, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_27 :
    pcp047_odBoxOk 7
      ⟨5883, 6011, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_28 :
    pcp047_odBoxOk 7
      ⟨6011, 6139, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_29 :
    pcp047_odBoxOk 7
      ⟨6139, 6267, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_30 :
    pcp047_odBoxOk 7
      ⟨6267, 6395, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_31 :
    pcp047_odBoxOk 7
      ⟨6395, 6523, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_32 :
    pcp047_odBoxOk 7
      ⟨6523, 6779, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_33 :
    pcp047_odBoxOk 7
      ⟨6779, 7035, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_34 :
    pcp047_odBoxOk 7
      ⟨7035, 7291, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_35 :
    pcp047_odBoxOk 7
      ⟨7291, 7547, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_36 :
    pcp047_odBoxOk 7
      ⟨7547, 7803, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_37 :
    pcp047_odBoxOk 7
      ⟨7803, 8059, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_38 :
    pcp047_odBoxOk 7
      ⟨8059, 8315, 512, 33, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_39 :
    pcp047_odBoxOk 7
      ⟨8315, 8571, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_40 :
    pcp047_odBoxOk 7
      ⟨8571, 8827, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_41 :
    pcp047_odBoxOk 7
      ⟨8827, 9083, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_42 :
    pcp047_odBoxOk 7
      ⟨9083, 9339, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_43 :
    pcp047_odBoxOk 7
      ⟨9339, 9595, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_44 :
    pcp047_odBoxOk 7
      ⟨9595, 9851, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_45 :
    pcp047_odBoxOk 7
      ⟨9851, 10107, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_46 :
    pcp047_odBoxOk 7
      ⟨10107, 10619, 512, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_47 :
    pcp047_odBoxOk 7
      ⟨10619, 11131, 512, 28, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_48 :
    pcp047_odBoxOk 7
      ⟨11131, 11643, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_49 :
    pcp047_odBoxOk 7
      ⟨11643, 12155, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_50 :
    pcp047_odBoxOk 7
      ⟨12155, 12667, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_51 :
    pcp047_odBoxOk 7
      ⟨12667, 13179, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_52 :
    pcp047_odBoxOk 7
      ⟨13179, 13691, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_53 :
    pcp047_odBoxOk 7
      ⟨13691, 14203, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_54 :
    pcp047_odBoxOk 7
      ⟨14203, 14715, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_55 :
    pcp047_odBoxOk 7
      ⟨14715, 15227, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_56 :
    pcp047_odBoxOk 7
      ⟨15227, 15739, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_57 :
    pcp047_odBoxOk 7
      ⟨15739, 16763, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_58 :
    pcp047_odBoxOk 7
      ⟨16763, 17787, 512, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_59 :
    pcp047_odBoxOk 7
      ⟨17787, 18811, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_60 :
    pcp047_odBoxOk 7
      ⟨18811, 19835, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_61 :
    pcp047_odBoxOk 7
      ⟨19835, 20859, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_62 :
    pcp047_odBoxOk 7
      ⟨20859, 21883, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_63 :
    pcp047_odBoxOk 7
      ⟨21883, 22907, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od7_s1_64 :
    pcp047_odBoxOk 7
      ⟨22907, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp047_od7_s1_boxes : List OddFastBox :=
  [⟨4537, 4539, 512, 46, 14, 1, false⟩, ⟨4539, 4543, 512, 40, 14, 1, false⟩,
   ⟨4543, 4547, 512, 40, 12, 1, false⟩, ⟨4547, 4555, 512, 40, 13, 1, false⟩,
   ⟨4555, 4563, 512, 40, 11, 1, false⟩, ⟨4563, 4571, 512, 40, 10, 1, false⟩,
   ⟨4571, 4587, 512, 40, 12, 1, false⟩, ⟨4587, 4603, 512, 40, 10, 1, false⟩,
   ⟨4603, 4619, 512, 40, 9, 1, false⟩, ⟨4619, 4635, 512, 39, 9, 1, false⟩,
   ⟨4635, 4667, 512, 39, 10, 1, false⟩, ⟨4667, 4699, 512, 39, 9, 1, false⟩,
   ⟨4699, 4731, 512, 39, 8, 1, false⟩, ⟨4731, 4763, 512, 39, 8, 1, false⟩,
   ⟨4763, 4795, 512, 39, 7, 1, false⟩, ⟨4795, 4859, 512, 39, 10, 1, false⟩,
   ⟨4859, 4923, 512, 39, 8, 1, false⟩, ⟨4923, 4987, 512, 39, 7, 1, false⟩,
   ⟨4987, 5051, 512, 39, 7, 1, false⟩, ⟨5051, 5115, 512, 39, 7, 1, false⟩,
   ⟨5115, 5179, 512, 39, 6, 1, false⟩, ⟨5179, 5243, 512, 38, 6, 1, false⟩,
   ⟨5243, 5371, 512, 38, 9, 1, false⟩, ⟨5371, 5499, 512, 38, 7, 1, false⟩,
   ⟨5499, 5627, 512, 38, 7, 1, false⟩, ⟨5627, 5755, 512, 38, 6, 1, false⟩,
   ⟨5755, 5883, 512, 37, 6, 1, false⟩, ⟨5883, 6011, 512, 37, 6, 1, false⟩,
   ⟨6011, 6139, 512, 37, 6, 1, false⟩, ⟨6139, 6267, 512, 37, 5, 1, false⟩,
   ⟨6267, 6395, 512, 36, 5, 1, false⟩, ⟨6395, 6523, 512, 36, 5, 1, false⟩,
   ⟨6523, 6779, 512, 36, 9, 1, false⟩, ⟨6779, 7035, 512, 35, 7, 1, false⟩,
   ⟨7035, 7291, 512, 35, 6, 1, false⟩, ⟨7291, 7547, 512, 34, 6, 1, false⟩,
   ⟨7547, 7803, 512, 34, 6, 1, false⟩, ⟨7803, 8059, 512, 33, 5, 1, false⟩,
   ⟨8059, 8315, 512, 33, 8, 0, false⟩, ⟨8315, 8571, 512, 32, 6, 0, false⟩,
   ⟨8571, 8827, 512, 32, 6, 0, false⟩, ⟨8827, 9083, 512, 31, 5, 0, false⟩,
   ⟨9083, 9339, 512, 31, 5, 0, false⟩, ⟨9339, 9595, 512, 30, 5, 0, false⟩,
   ⟨9595, 9851, 512, 30, 5, 0, false⟩, ⟨9851, 10107, 512, 29, 5, 0, false⟩,
   ⟨10107, 10619, 512, 29, 7, 1, false⟩, ⟨10619, 11131, 512, 28, 8, 0, false⟩,
   ⟨11131, 11643, 512, 27, 6, 0, false⟩, ⟨11643, 12155, 512, 26, 5, 0, false⟩,
   ⟨12155, 12667, 512, 25, 5, 0, false⟩, ⟨12667, 13179, 512, 24, 5, 0, false⟩,
   ⟨13179, 13691, 512, 23, 5, 0, false⟩, ⟨13691, 14203, 512, 22, 4, 0, false⟩,
   ⟨14203, 14715, 512, 21, 4, 0, false⟩, ⟨14715, 15227, 512, 20, 4, 0, false⟩,
   ⟨15227, 15739, 512, 19, 4, 0, false⟩, ⟨15739, 16763, 512, 18, 6, 0, false⟩,
   ⟨16763, 17787, 512, 16, 6, 0, false⟩, ⟨17787, 18811, 512, 14, 5, 0, false⟩,
   ⟨18811, 19835, 512, 12, 5, 0, false⟩, ⟨19835, 20859, 512, 10, 5, 0, false⟩,
   ⟨20859, 21883, 512, 8, 4, 0, false⟩, ⟨21883, 22907, 512, 6, 4, 0, false⟩,
   ⟨22907, 24576, 512, 4, 4, 0, false⟩]
theorem pcp047_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 7 48 1 24576 512 4537 512 pcp047_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od7_s1_64 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od7_s1 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 7
        4537 512 24576 512) :=
  pcp047_oddSeg 7 4537 512 (by decide) 24576 512 (by decide)
    pcp047_od7_s1_boxes rfl pcp047_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
