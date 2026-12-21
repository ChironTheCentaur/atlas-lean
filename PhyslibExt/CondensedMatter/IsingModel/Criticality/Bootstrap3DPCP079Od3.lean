/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP079Core

/-!
# Parent Odd Continuum Chunk 3 for `[1021/2000,64/125]x[523/400,527/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp079_od3_s0_0 :
    pcp079_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_1 :
    pcp079_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_2 :
    pcp079_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_3 :
    pcp079_odBoxOk 3
      ⟨131, 132, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_4 :
    pcp079_odBoxOk 3
      ⟨132, 133, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_5 :
    pcp079_odBoxOk 3
      ⟨266, 267, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_6 :
    pcp079_odBoxOk 3
      ⟨534, 535, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_7 :
    pcp079_odBoxOk 3
      ⟨1070, 1071, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp079_od3_s0_8 :
    pcp079_odBoxOk 3
      ⟨2142, 2143, 512, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp079_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 16, 1, true⟩,
   ⟨132, 133, 32, 44, 15, 4, true⟩, ⟨266, 267, 64, 44, 13, 4, true⟩,
   ⟨534, 535, 128, 44, 14, 4, true⟩, ⟨1070, 1071, 256, 50, 15, 4, true⟩,
   ⟨2142, 2143, 512, 50, 17, 5, true⟩]
theorem pcp079_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp079_pPos pcp079_pNeg pcp079_pPosCol pcp079_pNegCol
      1021 1024 2615 2635 2000 3 48 1 2143 512 128 32 pcp079_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp079_od3_s0 :
    OnRect 1021 1024 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp079_alpha 48 1 3
        128 32 2143 512) :=
  pcp079_oddSeg 3 128 32 (by decide) 2143 512 (by decide)
    pcp079_od3_s0_boxes rfl pcp079_od3_s0_ok

theorem pcp079_od3_s1_0 :
    pcp079_odBoxOk 3
      ⟨2543, 2545, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_1 :
    pcp079_odBoxOk 3
      ⟨2545, 2549, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_2 :
    pcp079_odBoxOk 3
      ⟨2549, 2557, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_3 :
    pcp079_odBoxOk 3
      ⟨2557, 2573, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_4 :
    pcp079_odBoxOk 3
      ⟨2573, 2589, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_5 :
    pcp079_odBoxOk 3
      ⟨2589, 2605, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_6 :
    pcp079_odBoxOk 3
      ⟨2605, 2621, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_7 :
    pcp079_odBoxOk 3
      ⟨2621, 2637, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_8 :
    pcp079_odBoxOk 3
      ⟨2637, 2669, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_9 :
    pcp079_odBoxOk 3
      ⟨2669, 2701, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_10 :
    pcp079_odBoxOk 3
      ⟨2701, 2733, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_11 :
    pcp079_odBoxOk 3
      ⟨2733, 2765, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_12 :
    pcp079_odBoxOk 3
      ⟨2765, 2797, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_13 :
    pcp079_odBoxOk 3
      ⟨2797, 2829, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_14 :
    pcp079_odBoxOk 3
      ⟨2829, 2861, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_15 :
    pcp079_odBoxOk 3
      ⟨2861, 2893, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_16 :
    pcp079_odBoxOk 3
      ⟨2893, 2925, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_17 :
    pcp079_odBoxOk 3
      ⟨2925, 2989, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_18 :
    pcp079_odBoxOk 3
      ⟨2989, 3053, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_19 :
    pcp079_odBoxOk 3
      ⟨3053, 3117, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_20 :
    pcp079_odBoxOk 3
      ⟨3117, 3181, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_21 :
    pcp079_odBoxOk 3
      ⟨3181, 3245, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_22 :
    pcp079_odBoxOk 3
      ⟨3245, 3309, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_23 :
    pcp079_odBoxOk 3
      ⟨3309, 3373, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_24 :
    pcp079_odBoxOk 3
      ⟨3373, 3437, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_25 :
    pcp079_odBoxOk 3
      ⟨3437, 3501, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_26 :
    pcp079_odBoxOk 3
      ⟨3501, 3565, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_27 :
    pcp079_odBoxOk 3
      ⟨3565, 3629, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_28 :
    pcp079_odBoxOk 3
      ⟨3629, 3693, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_29 :
    pcp079_odBoxOk 3
      ⟨3693, 3821, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_30 :
    pcp079_odBoxOk 3
      ⟨3821, 3949, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_31 :
    pcp079_odBoxOk 3
      ⟨3949, 4077, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_32 :
    pcp079_odBoxOk 3
      ⟨4077, 4205, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_33 :
    pcp079_odBoxOk 3
      ⟨4205, 4333, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_34 :
    pcp079_odBoxOk 3
      ⟨4333, 4461, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_35 :
    pcp079_odBoxOk 3
      ⟨4461, 4589, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_36 :
    pcp079_odBoxOk 3
      ⟨4589, 4717, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_37 :
    pcp079_odBoxOk 3
      ⟨4717, 4845, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_38 :
    pcp079_odBoxOk 3
      ⟨4845, 4973, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_39 :
    pcp079_odBoxOk 3
      ⟨4973, 5101, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_40 :
    pcp079_odBoxOk 3
      ⟨5101, 5229, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_41 :
    pcp079_odBoxOk 3
      ⟨5229, 5485, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_42 :
    pcp079_odBoxOk 3
      ⟨5485, 5741, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_43 :
    pcp079_odBoxOk 3
      ⟨5741, 5997, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_44 :
    pcp079_odBoxOk 3
      ⟨5997, 6253, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_45 :
    pcp079_odBoxOk 3
      ⟨6253, 6509, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_46 :
    pcp079_odBoxOk 3
      ⟨6509, 6765, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_47 :
    pcp079_odBoxOk 3
      ⟨6765, 7021, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_48 :
    pcp079_odBoxOk 3
      ⟨7021, 7277, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_49 :
    pcp079_odBoxOk 3
      ⟨7277, 7533, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_50 :
    pcp079_odBoxOk 3
      ⟨7533, 7789, 512, 34, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_51 :
    pcp079_odBoxOk 3
      ⟨7789, 8045, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_52 :
    pcp079_odBoxOk 3
      ⟨8045, 8301, 512, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_53 :
    pcp079_odBoxOk 3
      ⟨8301, 8813, 512, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_54 :
    pcp079_odBoxOk 3
      ⟨8813, 9325, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_55 :
    pcp079_odBoxOk 3
      ⟨9325, 9837, 512, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_56 :
    pcp079_odBoxOk 3
      ⟨9837, 10349, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_57 :
    pcp079_odBoxOk 3
      ⟨10349, 10861, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_58 :
    pcp079_odBoxOk 3
      ⟨10861, 11373, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_59 :
    pcp079_odBoxOk 3
      ⟨11373, 11885, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_60 :
    pcp079_odBoxOk 3
      ⟨11885, 12397, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_61 :
    pcp079_odBoxOk 3
      ⟨12397, 12909, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_62 :
    pcp079_odBoxOk 3
      ⟨12909, 13421, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_63 :
    pcp079_odBoxOk 3
      ⟨13421, 13933, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_64 :
    pcp079_odBoxOk 3
      ⟨13933, 14445, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_65 :
    pcp079_odBoxOk 3
      ⟨14445, 15469, 512, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_66 :
    pcp079_odBoxOk 3
      ⟨15469, 16493, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_67 :
    pcp079_odBoxOk 3
      ⟨16493, 17517, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_68 :
    pcp079_odBoxOk 3
      ⟨17517, 18541, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_69 :
    pcp079_odBoxOk 3
      ⟨18541, 19565, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_70 :
    pcp079_odBoxOk 3
      ⟨19565, 20589, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_71 :
    pcp079_odBoxOk 3
      ⟨20589, 21613, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_72 :
    pcp079_odBoxOk 3
      ⟨21613, 22637, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_73 :
    pcp079_odBoxOk 3
      ⟨45274, 47213, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od3_s1_74 :
    pcp079_odBoxOk 3
      ⟨47213, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp079_od3_s1_boxes : List OddFastBox :=
  [⟨2543, 2545, 512, 50, 13, 1, false⟩, ⟨2545, 2549, 512, 44, 12, 1, false⟩,
   ⟨2549, 2557, 512, 44, 12, 1, false⟩, ⟨2557, 2573, 512, 44, 13, 1, false⟩,
   ⟨2573, 2589, 512, 43, 11, 1, false⟩, ⟨2589, 2605, 512, 43, 11, 1, false⟩,
   ⟨2605, 2621, 512, 43, 11, 1, false⟩, ⟨2621, 2637, 512, 43, 10, 1, false⟩,
   ⟨2637, 2669, 512, 43, 12, 1, false⟩, ⟨2669, 2701, 512, 43, 11, 1, false⟩,
   ⟨2701, 2733, 512, 43, 10, 1, false⟩, ⟨2733, 2765, 512, 43, 10, 1, false⟩,
   ⟨2765, 2797, 512, 43, 9, 1, false⟩, ⟨2797, 2829, 512, 43, 9, 1, false⟩,
   ⟨2829, 2861, 512, 43, 9, 1, false⟩, ⟨2861, 2893, 512, 43, 9, 1, false⟩,
   ⟨2893, 2925, 512, 43, 8, 1, false⟩, ⟨2925, 2989, 512, 43, 11, 1, false⟩,
   ⟨2989, 3053, 512, 43, 9, 1, false⟩, ⟨3053, 3117, 512, 43, 9, 1, false⟩,
   ⟨3117, 3181, 512, 42, 8, 1, false⟩, ⟨3181, 3245, 512, 42, 8, 1, false⟩,
   ⟨3245, 3309, 512, 42, 8, 1, false⟩, ⟨3309, 3373, 512, 42, 7, 1, false⟩,
   ⟨3373, 3437, 512, 42, 7, 1, false⟩, ⟨3437, 3501, 512, 42, 7, 1, false⟩,
   ⟨3501, 3565, 512, 42, 7, 1, false⟩, ⟨3565, 3629, 512, 42, 7, 1, false⟩,
   ⟨3629, 3693, 512, 41, 6, 1, false⟩, ⟨3693, 3821, 512, 41, 9, 1, false⟩,
   ⟨3821, 3949, 512, 41, 7, 1, false⟩, ⟨3949, 4077, 512, 41, 7, 1, false⟩,
   ⟨4077, 4205, 512, 41, 7, 1, false⟩, ⟨4205, 4333, 512, 40, 6, 1, false⟩,
   ⟨4333, 4461, 512, 40, 6, 1, false⟩, ⟨4461, 4589, 512, 40, 6, 1, false⟩,
   ⟨4589, 4717, 512, 40, 6, 1, false⟩, ⟨4717, 4845, 512, 39, 5, 1, false⟩,
   ⟨4845, 4973, 512, 39, 5, 1, false⟩, ⟨4973, 5101, 512, 39, 5, 1, false⟩,
   ⟨5101, 5229, 512, 39, 5, 1, false⟩, ⟨5229, 5485, 512, 38, 8, 1, false⟩,
   ⟨5485, 5741, 512, 38, 7, 1, false⟩, ⟨5741, 5997, 512, 37, 6, 1, false⟩,
   ⟨5997, 6253, 512, 37, 5, 1, false⟩, ⟨6253, 6509, 512, 36, 5, 1, false⟩,
   ⟨6509, 6765, 512, 36, 5, 1, false⟩, ⟨6765, 7021, 512, 35, 5, 1, false⟩,
   ⟨7021, 7277, 512, 35, 5, 1, false⟩, ⟨7277, 7533, 512, 34, 5, 1, false⟩,
   ⟨7533, 7789, 512, 34, 4, 1, false⟩, ⟨7789, 8045, 512, 33, 6, 0, false⟩,
   ⟨8045, 8301, 512, 33, 5, 0, false⟩, ⟨8301, 8813, 512, 32, 7, 1, false⟩,
   ⟨8813, 9325, 512, 31, 6, 1, false⟩, ⟨9325, 9837, 512, 30, 8, 0, false⟩,
   ⟨9837, 10349, 512, 29, 6, 0, false⟩, ⟨10349, 10861, 512, 28, 5, 0, false⟩,
   ⟨10861, 11373, 512, 27, 5, 0, false⟩, ⟨11373, 11885, 512, 26, 5, 0, false⟩,
   ⟨11885, 12397, 512, 25, 4, 0, false⟩, ⟨12397, 12909, 512, 24, 4, 0, false⟩,
   ⟨12909, 13421, 512, 23, 4, 0, false⟩, ⟨13421, 13933, 512, 22, 4, 0, false⟩,
   ⟨13933, 14445, 512, 21, 4, 0, false⟩, ⟨14445, 15469, 512, 20, 7, 0, false⟩,
   ⟨15469, 16493, 512, 18, 5, 0, false⟩, ⟨16493, 17517, 512, 16, 5, 0, false⟩,
   ⟨17517, 18541, 512, 14, 5, 0, false⟩, ⟨18541, 19565, 512, 12, 5, 0, false⟩,
   ⟨19565, 20589, 512, 10, 4, 0, false⟩, ⟨20589, 21613, 512, 8, 4, 0, false⟩,
   ⟨21613, 22637, 512, 6, 4, 0, false⟩, ⟨45274, 47213, 1024, 4, 3, 0, false⟩,
   ⟨47213, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp079_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp079_pPos pcp079_pNeg pcp079_pPosCol pcp079_pNegCol
      1021 1024 2615 2635 2000 3 48 1 49152 1024 2543 512 pcp079_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od3_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp079_od3_s1 :
    OnRect 1021 1024 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp079_alpha 48 1 3
        2543 512 49152 1024) :=
  pcp079_oddSeg 3 2543 512 (by decide) 49152 1024 (by decide)
    pcp079_od3_s1_boxes rfl pcp079_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
