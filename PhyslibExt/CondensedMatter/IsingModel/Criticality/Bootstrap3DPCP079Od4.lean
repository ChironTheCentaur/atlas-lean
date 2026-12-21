/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP079Core

/-!
# Parent Odd Continuum Chunk 4 for `[1021/2000,64/125]x[523/400,527/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp079_od4_s0_0 :
    pcp079_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_1 :
    pcp079_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_2 :
    pcp079_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_3 :
    pcp079_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_4 :
    pcp079_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_5 :
    pcp079_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_6 :
    pcp079_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_7 :
    pcp079_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_8 :
    pcp079_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_9 :
    pcp079_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_10 :
    pcp079_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_11 :
    pcp079_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_12 :
    pcp079_odBoxOk 4
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_13 :
    pcp079_odBoxOk 4
      ⟨758, 759, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s0_14 :
    pcp079_odBoxOk 4
      ⟨3036, 3037, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp079_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 12, 1, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨378, 379, 64, 43, 12, 1, false⟩,
   ⟨758, 759, 128, 43, 14, 1, false⟩, ⟨3036, 3037, 512, 49, 15, 1, false⟩]
theorem pcp079_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp079_pPos pcp079_pNeg pcp079_pPosCol pcp079_pNegCol
      1021 1024 2615 2635 2000 4 48 1 3037 512 40 8 pcp079_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp079_od4_s0 :
    OnRect 1021 1024 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp079_alpha 48 1 4
        40 8 3037 512) :=
  pcp079_oddSeg 4 40 8 (by decide) 3037 512 (by decide)
    pcp079_od4_s0_boxes rfl pcp079_od4_s0_ok

theorem pcp079_od4_s1_0 :
    pcp079_odBoxOk 4
      ⟨3173, 3175, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_1 :
    pcp079_odBoxOk 4
      ⟨3175, 3179, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_2 :
    pcp079_odBoxOk 4
      ⟨3179, 3187, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_3 :
    pcp079_odBoxOk 4
      ⟨3187, 3203, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_4 :
    pcp079_odBoxOk 4
      ⟨3203, 3219, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_5 :
    pcp079_odBoxOk 4
      ⟨3219, 3251, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_6 :
    pcp079_odBoxOk 4
      ⟨3251, 3283, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_7 :
    pcp079_odBoxOk 4
      ⟨3283, 3315, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_8 :
    pcp079_odBoxOk 4
      ⟨3315, 3347, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_9 :
    pcp079_odBoxOk 4
      ⟨3347, 3379, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_10 :
    pcp079_odBoxOk 4
      ⟨3379, 3443, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_11 :
    pcp079_odBoxOk 4
      ⟨3443, 3507, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_12 :
    pcp079_odBoxOk 4
      ⟨3507, 3571, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_13 :
    pcp079_odBoxOk 4
      ⟨3571, 3635, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_14 :
    pcp079_odBoxOk 4
      ⟨3635, 3699, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_15 :
    pcp079_odBoxOk 4
      ⟨3699, 3763, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_16 :
    pcp079_odBoxOk 4
      ⟨3763, 3827, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_17 :
    pcp079_odBoxOk 4
      ⟨3827, 3891, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_18 :
    pcp079_odBoxOk 4
      ⟨3891, 3955, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_19 :
    pcp079_odBoxOk 4
      ⟨3955, 4019, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_20 :
    pcp079_odBoxOk 4
      ⟨4019, 4083, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_21 :
    pcp079_odBoxOk 4
      ⟨4083, 4147, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_22 :
    pcp079_odBoxOk 4
      ⟨4147, 4275, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_23 :
    pcp079_odBoxOk 4
      ⟨4275, 4403, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_24 :
    pcp079_odBoxOk 4
      ⟨4403, 4531, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_25 :
    pcp079_odBoxOk 4
      ⟨4531, 4659, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_26 :
    pcp079_odBoxOk 4
      ⟨4659, 4787, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_27 :
    pcp079_odBoxOk 4
      ⟨4787, 4915, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_28 :
    pcp079_odBoxOk 4
      ⟨4915, 5043, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_29 :
    pcp079_odBoxOk 4
      ⟨5043, 5171, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_30 :
    pcp079_odBoxOk 4
      ⟨5171, 5299, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_31 :
    pcp079_odBoxOk 4
      ⟨5299, 5427, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_32 :
    pcp079_odBoxOk 4
      ⟨5427, 5555, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_33 :
    pcp079_odBoxOk 4
      ⟨5555, 5683, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_34 :
    pcp079_odBoxOk 4
      ⟨5683, 5811, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_35 :
    pcp079_odBoxOk 4
      ⟨5811, 5939, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_36 :
    pcp079_odBoxOk 4
      ⟨5939, 6067, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_37 :
    pcp079_odBoxOk 4
      ⟨6067, 6195, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_38 :
    pcp079_odBoxOk 4
      ⟨6195, 6323, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_39 :
    pcp079_odBoxOk 4
      ⟨6323, 6451, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_40 :
    pcp079_odBoxOk 4
      ⟨6451, 6579, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_41 :
    pcp079_odBoxOk 4
      ⟨6579, 6707, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_42 :
    pcp079_odBoxOk 4
      ⟨6707, 6835, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_43 :
    pcp079_odBoxOk 4
      ⟨6835, 6963, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_44 :
    pcp079_odBoxOk 4
      ⟨6963, 7219, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_45 :
    pcp079_odBoxOk 4
      ⟨7219, 7475, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_46 :
    pcp079_odBoxOk 4
      ⟨7475, 7731, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_47 :
    pcp079_odBoxOk 4
      ⟨7731, 7987, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_48 :
    pcp079_odBoxOk 4
      ⟨7987, 8243, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_49 :
    pcp079_odBoxOk 4
      ⟨8243, 8499, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_50 :
    pcp079_odBoxOk 4
      ⟨8499, 8755, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_51 :
    pcp079_odBoxOk 4
      ⟨8755, 9011, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_52 :
    pcp079_odBoxOk 4
      ⟨9011, 9267, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_53 :
    pcp079_odBoxOk 4
      ⟨9267, 9523, 512, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_54 :
    pcp079_odBoxOk 4
      ⟨9523, 10035, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_55 :
    pcp079_odBoxOk 4
      ⟨10035, 10547, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_56 :
    pcp079_odBoxOk 4
      ⟨10547, 11059, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_57 :
    pcp079_odBoxOk 4
      ⟨11059, 11571, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_58 :
    pcp079_odBoxOk 4
      ⟨11571, 12083, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_59 :
    pcp079_odBoxOk 4
      ⟨12083, 12595, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_60 :
    pcp079_odBoxOk 4
      ⟨12595, 13107, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_61 :
    pcp079_odBoxOk 4
      ⟨13107, 13619, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_62 :
    pcp079_odBoxOk 4
      ⟨13619, 14131, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_63 :
    pcp079_odBoxOk 4
      ⟨14131, 15155, 512, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_64 :
    pcp079_odBoxOk 4
      ⟨15155, 16179, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_65 :
    pcp079_odBoxOk 4
      ⟨16179, 17203, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_66 :
    pcp079_odBoxOk 4
      ⟨17203, 18227, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_67 :
    pcp079_odBoxOk 4
      ⟨18227, 19251, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_68 :
    pcp079_odBoxOk 4
      ⟨19251, 20275, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_69 :
    pcp079_odBoxOk 4
      ⟨20275, 21299, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_70 :
    pcp079_odBoxOk 4
      ⟨21299, 22323, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_71 :
    pcp079_odBoxOk 4
      ⟨22323, 23347, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od4_s1_72 :
    pcp079_odBoxOk 4
      ⟨23347, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp079_od4_s1_boxes : List OddFastBox :=
  [⟨3173, 3175, 512, 48, 13, 1, false⟩, ⟨3175, 3179, 512, 42, 12, 1, false⟩,
   ⟨3179, 3187, 512, 42, 12, 1, false⟩, ⟨3187, 3203, 512, 42, 12, 1, false⟩,
   ⟨3203, 3219, 512, 42, 10, 1, false⟩, ⟨3219, 3251, 512, 42, 12, 1, false⟩,
   ⟨3251, 3283, 512, 42, 10, 1, false⟩, ⟨3283, 3315, 512, 42, 9, 1, false⟩,
   ⟨3315, 3347, 512, 42, 9, 1, false⟩, ⟨3347, 3379, 512, 42, 9, 1, false⟩,
   ⟨3379, 3443, 512, 42, 12, 1, false⟩, ⟨3443, 3507, 512, 42, 9, 1, false⟩,
   ⟨3507, 3571, 512, 42, 9, 1, false⟩, ⟨3571, 3635, 512, 42, 8, 1, false⟩,
   ⟨3635, 3699, 512, 41, 8, 1, false⟩, ⟨3699, 3763, 512, 41, 7, 1, false⟩,
   ⟨3763, 3827, 512, 41, 7, 1, false⟩, ⟨3827, 3891, 512, 41, 7, 1, false⟩,
   ⟨3891, 3955, 512, 41, 7, 1, false⟩, ⟨3955, 4019, 512, 41, 7, 1, false⟩,
   ⟨4019, 4083, 512, 41, 7, 1, false⟩, ⟨4083, 4147, 512, 41, 7, 1, false⟩,
   ⟨4147, 4275, 512, 40, 9, 1, false⟩, ⟨4275, 4403, 512, 40, 8, 1, false⟩,
   ⟨4403, 4531, 512, 40, 8, 1, false⟩, ⟨4531, 4659, 512, 40, 7, 1, false⟩,
   ⟨4659, 4787, 512, 39, 7, 1, false⟩, ⟨4787, 4915, 512, 39, 7, 1, false⟩,
   ⟨4915, 5043, 512, 39, 7, 1, false⟩, ⟨5043, 5171, 512, 39, 7, 1, false⟩,
   ⟨5171, 5299, 512, 38, 7, 1, false⟩, ⟨5299, 5427, 512, 38, 7, 1, false⟩,
   ⟨5427, 5555, 512, 38, 7, 1, false⟩, ⟨5555, 5683, 512, 38, 7, 1, false⟩,
   ⟨5683, 5811, 512, 37, 6, 1, false⟩, ⟨5811, 5939, 512, 37, 6, 1, false⟩,
   ⟨5939, 6067, 512, 37, 6, 1, false⟩, ⟨6067, 6195, 512, 37, 6, 1, false⟩,
   ⟨6195, 6323, 512, 36, 6, 1, false⟩, ⟨6323, 6451, 512, 36, 5, 1, false⟩,
   ⟨6451, 6579, 512, 36, 5, 1, false⟩, ⟨6579, 6707, 512, 36, 5, 1, false⟩,
   ⟨6707, 6835, 512, 35, 5, 1, false⟩, ⟨6835, 6963, 512, 35, 5, 1, false⟩,
   ⟨6963, 7219, 512, 35, 7, 1, false⟩, ⟨7219, 7475, 512, 34, 6, 1, false⟩,
   ⟨7475, 7731, 512, 34, 6, 1, false⟩, ⟨7731, 7987, 512, 33, 5, 1, false⟩,
   ⟨7987, 8243, 512, 33, 5, 1, false⟩, ⟨8243, 8499, 512, 32, 5, 1, false⟩,
   ⟨8499, 8755, 512, 32, 5, 1, false⟩, ⟨8755, 9011, 512, 31, 5, 1, false⟩,
   ⟨9011, 9267, 512, 31, 5, 1, false⟩, ⟨9267, 9523, 512, 30, 4, 1, false⟩,
   ⟨9523, 10035, 512, 30, 6, 1, false⟩, ⟨10035, 10547, 512, 29, 6, 1, false⟩,
   ⟨10547, 11059, 512, 28, 5, 1, false⟩, ⟨11059, 11571, 512, 27, 6, 0, false⟩,
   ⟨11571, 12083, 512, 26, 5, 0, false⟩, ⟨12083, 12595, 512, 25, 5, 0, false⟩,
   ⟨12595, 13107, 512, 24, 5, 0, false⟩, ⟨13107, 13619, 512, 23, 4, 0, false⟩,
   ⟨13619, 14131, 512, 22, 4, 0, false⟩, ⟨14131, 15155, 512, 21, 6, 1, false⟩,
   ⟨15155, 16179, 512, 19, 6, 0, false⟩, ⟨16179, 17203, 512, 17, 5, 0, false⟩,
   ⟨17203, 18227, 512, 15, 5, 0, false⟩, ⟨18227, 19251, 512, 13, 5, 0, false⟩,
   ⟨19251, 20275, 512, 11, 4, 0, false⟩, ⟨20275, 21299, 512, 9, 4, 0, false⟩,
   ⟨21299, 22323, 512, 7, 4, 0, false⟩, ⟨22323, 23347, 512, 5, 4, 0, false⟩,
   ⟨23347, 24576, 512, 3, 3, 0, false⟩]
theorem pcp079_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp079_pPos pcp079_pNeg pcp079_pPosCol pcp079_pNegCol
      1021 1024 2615 2635 2000 4 48 1 24576 512 3173 512 pcp079_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od4_s1_72 <|
  checkOddSegFast_nil (by decide)

theorem pcp079_od4_s1 :
    OnRect 1021 1024 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp079_alpha 48 1 4
        3173 512 24576 512) :=
  pcp079_oddSeg 4 3173 512 (by decide) 24576 512 (by decide)
    pcp079_od4_s1_boxes rfl pcp079_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
