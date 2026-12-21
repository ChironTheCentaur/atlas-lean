/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP077Core

/-!
# Parent Odd Continuum Chunk 2 for `[509/1000,1021/2000]x[513/400,517/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp077_od2_s0_0 :
    pcp077_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp077_od2_s0_1 :
    pcp077_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od2_s0_2 :
    pcp077_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od2_s0_3 :
    pcp077_odBoxOk 2
      ⟨52, 53, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od2_s0_4 :
    pcp077_odBoxOk 2
      ⟨106, 107, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od2_s0_5 :
    pcp077_odBoxOk 2
      ⟨214, 215, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp077_od2_s0_6 :
    pcp077_odBoxOk 2
      ⟨215, 216, 64, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp077_od2_s0_7 :
    pcp077_odBoxOk 2
      ⟨1728, 1729, 512, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp077_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 12, 1, true⟩,
   ⟨52, 53, 16, 45, 16, 1, true⟩, ⟨106, 107, 32, 45, 13, 1, true⟩,
   ⟨214, 215, 64, 45, 13, 1, true⟩, ⟨215, 216, 64, 45, 15, 4, true⟩,
   ⟨1728, 1729, 512, 51, 16, 4, true⟩]
theorem pcp077_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 2 48 1 1729 512 24 8 pcp077_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp077_od2_s0 :
    OnRect 1018 1021 2565 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 2
        24 8 1729 512) :=
  pcp077_oddSeg 2 24 8 (by decide) 1729 512 (by decide)
    pcp077_od2_s0_boxes rfl pcp077_od2_s0_ok

theorem pcp077_od2_s1_0 :
    pcp077_odBoxOk 2
      ⟨2497, 2499, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_1 :
    pcp077_odBoxOk 2
      ⟨2499, 2503, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_2 :
    pcp077_odBoxOk 2
      ⟨2503, 2511, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_3 :
    pcp077_odBoxOk 2
      ⟨2511, 2527, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_4 :
    pcp077_odBoxOk 2
      ⟨2527, 2543, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_5 :
    pcp077_odBoxOk 2
      ⟨2543, 2559, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_6 :
    pcp077_odBoxOk 2
      ⟨2559, 2591, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_7 :
    pcp077_odBoxOk 2
      ⟨2591, 2623, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_8 :
    pcp077_odBoxOk 2
      ⟨2623, 2655, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_9 :
    pcp077_odBoxOk 2
      ⟨2655, 2687, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_10 :
    pcp077_odBoxOk 2
      ⟨2687, 2719, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_11 :
    pcp077_odBoxOk 2
      ⟨2719, 2751, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_12 :
    pcp077_odBoxOk 2
      ⟨2751, 2783, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_13 :
    pcp077_odBoxOk 2
      ⟨2783, 2815, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_14 :
    pcp077_odBoxOk 2
      ⟨2815, 2847, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_15 :
    pcp077_odBoxOk 2
      ⟨2847, 2911, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_16 :
    pcp077_odBoxOk 2
      ⟨2911, 2975, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_17 :
    pcp077_odBoxOk 2
      ⟨2975, 3039, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_18 :
    pcp077_odBoxOk 2
      ⟨3039, 3103, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_19 :
    pcp077_odBoxOk 2
      ⟨3103, 3167, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_20 :
    pcp077_odBoxOk 2
      ⟨3167, 3231, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_21 :
    pcp077_odBoxOk 2
      ⟨3231, 3295, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_22 :
    pcp077_odBoxOk 2
      ⟨3295, 3359, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_23 :
    pcp077_odBoxOk 2
      ⟨3359, 3423, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_24 :
    pcp077_odBoxOk 2
      ⟨3423, 3487, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_25 :
    pcp077_odBoxOk 2
      ⟨3487, 3551, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_26 :
    pcp077_odBoxOk 2
      ⟨3551, 3615, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_27 :
    pcp077_odBoxOk 2
      ⟨3615, 3679, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_28 :
    pcp077_odBoxOk 2
      ⟨3679, 3743, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_29 :
    pcp077_odBoxOk 2
      ⟨3743, 3807, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_30 :
    pcp077_odBoxOk 2
      ⟨3807, 3871, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_31 :
    pcp077_odBoxOk 2
      ⟨3871, 3935, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_32 :
    pcp077_odBoxOk 2
      ⟨3935, 3999, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_33 :
    pcp077_odBoxOk 2
      ⟨3999, 4063, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_34 :
    pcp077_odBoxOk 2
      ⟨4063, 4127, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_35 :
    pcp077_odBoxOk 2
      ⟨4127, 4191, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_36 :
    pcp077_odBoxOk 2
      ⟨4191, 4255, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_37 :
    pcp077_odBoxOk 2
      ⟨4255, 4319, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_38 :
    pcp077_odBoxOk 2
      ⟨4319, 4383, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_39 :
    pcp077_odBoxOk 2
      ⟨4383, 4447, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_40 :
    pcp077_odBoxOk 2
      ⟨4447, 4511, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_41 :
    pcp077_odBoxOk 2
      ⟨4511, 4639, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_42 :
    pcp077_odBoxOk 2
      ⟨4639, 4767, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_43 :
    pcp077_odBoxOk 2
      ⟨4767, 4895, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_44 :
    pcp077_odBoxOk 2
      ⟨4895, 5023, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_45 :
    pcp077_odBoxOk 2
      ⟨5023, 5151, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_46 :
    pcp077_odBoxOk 2
      ⟨5151, 5279, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_47 :
    pcp077_odBoxOk 2
      ⟨5279, 5407, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_48 :
    pcp077_odBoxOk 2
      ⟨5407, 5535, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_49 :
    pcp077_odBoxOk 2
      ⟨5535, 5663, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_50 :
    pcp077_odBoxOk 2
      ⟨5663, 5791, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_51 :
    pcp077_odBoxOk 2
      ⟨5791, 5919, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_52 :
    pcp077_odBoxOk 2
      ⟨5919, 6047, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_53 :
    pcp077_odBoxOk 2
      ⟨6047, 6175, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_54 :
    pcp077_odBoxOk 2
      ⟨6175, 6303, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_55 :
    pcp077_odBoxOk 2
      ⟨6303, 6431, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_56 :
    pcp077_odBoxOk 2
      ⟨6431, 6559, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_57 :
    pcp077_odBoxOk 2
      ⟨6559, 6815, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_58 :
    pcp077_odBoxOk 2
      ⟨6815, 7071, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_59 :
    pcp077_odBoxOk 2
      ⟨7071, 7327, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_60 :
    pcp077_odBoxOk 2
      ⟨7327, 7583, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_61 :
    pcp077_odBoxOk 2
      ⟨7583, 7839, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_62 :
    pcp077_odBoxOk 2
      ⟨7839, 8095, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_63 :
    pcp077_odBoxOk 2
      ⟨8095, 8351, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_64 :
    pcp077_odBoxOk 2
      ⟨8351, 8607, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_65 :
    pcp077_odBoxOk 2
      ⟨8607, 8863, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_66 :
    pcp077_odBoxOk 2
      ⟨8863, 9119, 512, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_67 :
    pcp077_odBoxOk 2
      ⟨9119, 9631, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_68 :
    pcp077_odBoxOk 2
      ⟨9631, 10143, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_69 :
    pcp077_odBoxOk 2
      ⟨10143, 10655, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_70 :
    pcp077_odBoxOk 2
      ⟨10655, 11167, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_71 :
    pcp077_odBoxOk 2
      ⟨11167, 11679, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_72 :
    pcp077_odBoxOk 2
      ⟨11679, 12191, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_73 :
    pcp077_odBoxOk 2
      ⟨12191, 12703, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_74 :
    pcp077_odBoxOk 2
      ⟨12703, 13215, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_75 :
    pcp077_odBoxOk 2
      ⟨13215, 13727, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_76 :
    pcp077_odBoxOk 2
      ⟨13727, 14751, 512, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_77 :
    pcp077_odBoxOk 2
      ⟨14751, 15775, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_78 :
    pcp077_odBoxOk 2
      ⟨15775, 16799, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_79 :
    pcp077_odBoxOk 2
      ⟨16799, 17823, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_80 :
    pcp077_odBoxOk 2
      ⟨17823, 18847, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_81 :
    pcp077_odBoxOk 2
      ⟨18847, 19871, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_82 :
    pcp077_odBoxOk 2
      ⟨19871, 20895, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_83 :
    pcp077_odBoxOk 2
      ⟨20895, 21919, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_84 :
    pcp077_odBoxOk 2
      ⟨21919, 22943, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp077_od2_s1_85 :
    pcp077_odBoxOk 2
      ⟨22943, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp077_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2497, 2499, 512, 50, 13, 1, false⟩, ⟨2499, 2503, 512, 44, 13, 1, false⟩,
   ⟨2503, 2511, 512, 44, 12, 1, false⟩, ⟨2511, 2527, 512, 44, 13, 1, false⟩,
   ⟨2527, 2543, 512, 44, 11, 1, false⟩, ⟨2543, 2559, 512, 44, 11, 1, false⟩,
   ⟨2559, 2591, 512, 44, 14, 1, false⟩, ⟨2591, 2623, 512, 43, 11, 1, false⟩,
   ⟨2623, 2655, 512, 43, 10, 1, false⟩, ⟨2655, 2687, 512, 43, 10, 1, false⟩,
   ⟨2687, 2719, 512, 43, 9, 1, false⟩, ⟨2719, 2751, 512, 43, 9, 1, false⟩,
   ⟨2751, 2783, 512, 43, 9, 1, false⟩, ⟨2783, 2815, 512, 43, 9, 1, false⟩,
   ⟨2815, 2847, 512, 43, 9, 1, false⟩, ⟨2847, 2911, 512, 43, 11, 1, false⟩,
   ⟨2911, 2975, 512, 43, 10, 1, false⟩, ⟨2975, 3039, 512, 43, 9, 1, false⟩,
   ⟨3039, 3103, 512, 43, 9, 1, false⟩, ⟨3103, 3167, 512, 42, 9, 1, false⟩,
   ⟨3167, 3231, 512, 42, 8, 1, false⟩, ⟨3231, 3295, 512, 42, 8, 1, false⟩,
   ⟨3295, 3359, 512, 42, 8, 1, false⟩, ⟨3359, 3423, 512, 42, 8, 1, false⟩,
   ⟨3423, 3487, 512, 42, 7, 1, false⟩, ⟨3487, 3551, 512, 42, 7, 1, false⟩,
   ⟨3551, 3615, 512, 42, 7, 1, false⟩, ⟨3615, 3679, 512, 41, 7, 1, false⟩,
   ⟨3679, 3743, 512, 41, 7, 1, false⟩, ⟨3743, 3807, 512, 41, 7, 1, false⟩,
   ⟨3807, 3871, 512, 41, 7, 1, false⟩, ⟨3871, 3935, 512, 41, 7, 1, false⟩,
   ⟨3935, 3999, 512, 41, 7, 1, false⟩, ⟨3999, 4063, 512, 41, 7, 1, false⟩,
   ⟨4063, 4127, 512, 41, 7, 1, false⟩, ⟨4127, 4191, 512, 40, 7, 1, false⟩,
   ⟨4191, 4255, 512, 40, 7, 1, false⟩, ⟨4255, 4319, 512, 40, 7, 1, false⟩,
   ⟨4319, 4383, 512, 40, 7, 1, false⟩, ⟨4383, 4447, 512, 40, 7, 1, false⟩,
   ⟨4447, 4511, 512, 40, 7, 1, false⟩, ⟨4511, 4639, 512, 40, 10, 1, false⟩,
   ⟨4639, 4767, 512, 39, 9, 1, false⟩, ⟨4767, 4895, 512, 39, 8, 1, false⟩,
   ⟨4895, 5023, 512, 39, 8, 1, false⟩, ⟨5023, 5151, 512, 39, 7, 1, false⟩,
   ⟨5151, 5279, 512, 38, 7, 1, false⟩, ⟨5279, 5407, 512, 38, 7, 1, false⟩,
   ⟨5407, 5535, 512, 38, 7, 1, false⟩, ⟨5535, 5663, 512, 38, 6, 1, false⟩,
   ⟨5663, 5791, 512, 37, 6, 1, false⟩, ⟨5791, 5919, 512, 37, 6, 1, false⟩,
   ⟨5919, 6047, 512, 37, 6, 1, false⟩, ⟨6047, 6175, 512, 37, 5, 1, false⟩,
   ⟨6175, 6303, 512, 36, 5, 1, false⟩, ⟨6303, 6431, 512, 36, 5, 1, false⟩,
   ⟨6431, 6559, 512, 36, 5, 1, false⟩, ⟨6559, 6815, 512, 36, 8, 1, false⟩,
   ⟨6815, 7071, 512, 35, 7, 1, false⟩, ⟨7071, 7327, 512, 35, 6, 1, false⟩]
def pcp077_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7327, 7583, 512, 34, 5, 1, false⟩, ⟨7583, 7839, 512, 34, 5, 1, false⟩,
   ⟨7839, 8095, 512, 33, 5, 1, false⟩, ⟨8095, 8351, 512, 33, 5, 1, false⟩,
   ⟨8351, 8607, 512, 32, 5, 1, false⟩, ⟨8607, 8863, 512, 32, 5, 1, false⟩,
   ⟨8863, 9119, 512, 31, 4, 1, false⟩, ⟨9119, 9631, 512, 31, 7, 1, false⟩,
   ⟨9631, 10143, 512, 30, 6, 1, false⟩, ⟨10143, 10655, 512, 29, 5, 1, false⟩,
   ⟨10655, 11167, 512, 28, 6, 0, false⟩, ⟨11167, 11679, 512, 27, 5, 0, false⟩,
   ⟨11679, 12191, 512, 26, 5, 0, false⟩, ⟨12191, 12703, 512, 25, 5, 0, false⟩,
   ⟨12703, 13215, 512, 24, 4, 0, false⟩, ⟨13215, 13727, 512, 23, 4, 0, false⟩,
   ⟨13727, 14751, 512, 22, 6, 1, false⟩, ⟨14751, 15775, 512, 20, 6, 0, false⟩,
   ⟨15775, 16799, 512, 18, 5, 0, false⟩, ⟨16799, 17823, 512, 16, 5, 0, false⟩,
   ⟨17823, 18847, 512, 14, 5, 0, false⟩, ⟨18847, 19871, 512, 12, 4, 0, false⟩,
   ⟨19871, 20895, 512, 10, 4, 0, false⟩, ⟨20895, 21919, 512, 8, 4, 0, false⟩,
   ⟨21919, 22943, 512, 6, 4, 0, false⟩, ⟨22943, 24576, 512, 4, 4, 0, false⟩]
def pcp077_od2_s1_boxes : List OddFastBox :=
  pcp077_od2_s1_boxes_c0 ++ pcp077_od2_s1_boxes_c1
private theorem pcp077_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 2 48 1 24576 512
      7327 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 2 48 1 24576 512
      2497 512 (pcp077_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_59 <|
  hr
private theorem pcp077_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 2 48 1 24576 512
      7327 512 pcp077_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp077_od2_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp077_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp077_pPos pcp077_pNeg pcp077_pPosCol pcp077_pNegCol
      1018 1021 2565 2585 2000 2 48 1 24576 512
      2497 512 pcp077_od2_s1_boxes = true :=
  pcp077_od2_s1_ok_s0 <|
  pcp077_od2_s1_ok_last

theorem pcp077_od2_s1 :
    OnRect 1018 1021 2565 2585 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp077_alpha 48 1 2
        2497 512 24576 512) :=
  pcp077_oddSeg 2 2497 512 (by decide) 24576 512 (by decide)
    pcp077_od2_s1_boxes rfl pcp077_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
