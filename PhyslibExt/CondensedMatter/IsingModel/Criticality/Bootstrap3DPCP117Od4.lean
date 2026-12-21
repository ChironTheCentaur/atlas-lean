/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP117Core

/-!
# Parent Odd Continuum Chunk 4 for `[1021/2000,64/125]x[253/200,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp117_od4_s0_0 :
    pcp117_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_1 :
    pcp117_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_2 :
    pcp117_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_3 :
    pcp117_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_4 :
    pcp117_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_5 :
    pcp117_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_6 :
    pcp117_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_7 :
    pcp117_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_8 :
    pcp117_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_9 :
    pcp117_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_10 :
    pcp117_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_11 :
    pcp117_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_12 :
    pcp117_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_13 :
    pcp117_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_14 :
    pcp117_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_15 :
    pcp117_odBoxOk 4
      ⟨383, 384, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_16 :
    pcp117_odBoxOk 4
      ⟨768, 769, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_17 :
    pcp117_odBoxOk 4
      ⟨769, 770, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s0_18 :
    pcp117_odBoxOk 4
      ⟨3080, 3081, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
def pcp117_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 1, true⟩, ⟨41, 42, 8, 43, 9, 1, true⟩, ⟨42, 43, 8, 43, 9, 1, true⟩,
   ⟨43, 44, 8, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 9, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 12, 1, false⟩, ⟨382, 383, 64, 43, 12, 1, false⟩,
   ⟨383, 384, 64, 43, 13, 1, false⟩, ⟨768, 769, 128, 42, 13, 1, false⟩,
   ⟨769, 770, 128, 42, 15, 1, false⟩, ⟨3080, 3081, 512, 48, 18, 1, false⟩]
theorem pcp117_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 4 48 1 3081 512 40 8 pcp117_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od4_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 4
        40 8 3081 512) :=
  pcp117_oddSeg 4 40 8 (by decide) 3081 512 (by decide)
    pcp117_od4_s0_boxes rfl pcp117_od4_s0_ok

theorem pcp117_od4_s1_0 :
    pcp117_odBoxOk 4
      ⟨3113, 3115, 512, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_1 :
    pcp117_odBoxOk 4
      ⟨3115, 3119, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_2 :
    pcp117_odBoxOk 4
      ⟨3119, 3127, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_3 :
    pcp117_odBoxOk 4
      ⟨3127, 3135, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_4 :
    pcp117_odBoxOk 4
      ⟨3135, 3151, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_5 :
    pcp117_odBoxOk 4
      ⟨3151, 3167, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_6 :
    pcp117_odBoxOk 4
      ⟨3167, 3183, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_7 :
    pcp117_odBoxOk 4
      ⟨3183, 3199, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_8 :
    pcp117_odBoxOk 4
      ⟨3199, 3231, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_9 :
    pcp117_odBoxOk 4
      ⟨3231, 3263, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_10 :
    pcp117_odBoxOk 4
      ⟨3263, 3295, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_11 :
    pcp117_odBoxOk 4
      ⟨3295, 3327, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_12 :
    pcp117_odBoxOk 4
      ⟨3327, 3359, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_13 :
    pcp117_odBoxOk 4
      ⟨3359, 3423, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_14 :
    pcp117_odBoxOk 4
      ⟨3423, 3487, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_15 :
    pcp117_odBoxOk 4
      ⟨3487, 3551, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_16 :
    pcp117_odBoxOk 4
      ⟨3551, 3615, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_17 :
    pcp117_odBoxOk 4
      ⟨3615, 3679, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_18 :
    pcp117_odBoxOk 4
      ⟨3679, 3743, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_19 :
    pcp117_odBoxOk 4
      ⟨3743, 3807, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_20 :
    pcp117_odBoxOk 4
      ⟨3807, 3871, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_21 :
    pcp117_odBoxOk 4
      ⟨3871, 3935, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_22 :
    pcp117_odBoxOk 4
      ⟨3935, 3999, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_23 :
    pcp117_odBoxOk 4
      ⟨3999, 4063, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_24 :
    pcp117_odBoxOk 4
      ⟨4063, 4127, 512, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_25 :
    pcp117_odBoxOk 4
      ⟨4127, 4255, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_26 :
    pcp117_odBoxOk 4
      ⟨4255, 4383, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_27 :
    pcp117_odBoxOk 4
      ⟨4383, 4511, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_28 :
    pcp117_odBoxOk 4
      ⟨4511, 4639, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_29 :
    pcp117_odBoxOk 4
      ⟨4639, 4767, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_30 :
    pcp117_odBoxOk 4
      ⟨4767, 4895, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_31 :
    pcp117_odBoxOk 4
      ⟨4895, 5023, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_32 :
    pcp117_odBoxOk 4
      ⟨5023, 5151, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_33 :
    pcp117_odBoxOk 4
      ⟨5151, 5279, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_34 :
    pcp117_odBoxOk 4
      ⟨5279, 5407, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_35 :
    pcp117_odBoxOk 4
      ⟨5407, 5535, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_36 :
    pcp117_odBoxOk 4
      ⟨5535, 5663, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_37 :
    pcp117_odBoxOk 4
      ⟨5663, 5791, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_38 :
    pcp117_odBoxOk 4
      ⟨5791, 5919, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_39 :
    pcp117_odBoxOk 4
      ⟨5919, 6047, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_40 :
    pcp117_odBoxOk 4
      ⟨6047, 6175, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_41 :
    pcp117_odBoxOk 4
      ⟨6175, 6303, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_42 :
    pcp117_odBoxOk 4
      ⟨6303, 6431, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_43 :
    pcp117_odBoxOk 4
      ⟨6431, 6559, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_44 :
    pcp117_odBoxOk 4
      ⟨6559, 6687, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_45 :
    pcp117_odBoxOk 4
      ⟨6687, 6815, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_46 :
    pcp117_odBoxOk 4
      ⟨6815, 7071, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_47 :
    pcp117_odBoxOk 4
      ⟨7071, 7327, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_48 :
    pcp117_odBoxOk 4
      ⟨7327, 7583, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_49 :
    pcp117_odBoxOk 4
      ⟨7583, 7839, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_50 :
    pcp117_odBoxOk 4
      ⟨7839, 8095, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_51 :
    pcp117_odBoxOk 4
      ⟨8095, 8351, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_52 :
    pcp117_odBoxOk 4
      ⟨8351, 8607, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_53 :
    pcp117_odBoxOk 4
      ⟨8607, 8863, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_54 :
    pcp117_odBoxOk 4
      ⟨8863, 9119, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_55 :
    pcp117_odBoxOk 4
      ⟨9119, 9375, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_56 :
    pcp117_odBoxOk 4
      ⟨9375, 9887, 512, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_57 :
    pcp117_odBoxOk 4
      ⟨9887, 10399, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_58 :
    pcp117_odBoxOk 4
      ⟨10399, 10911, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_59 :
    pcp117_odBoxOk 4
      ⟨10911, 11423, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_60 :
    pcp117_odBoxOk 4
      ⟨11423, 11935, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_61 :
    pcp117_odBoxOk 4
      ⟨11935, 12447, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_62 :
    pcp117_odBoxOk 4
      ⟨12447, 12959, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_63 :
    pcp117_odBoxOk 4
      ⟨12959, 13471, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_64 :
    pcp117_odBoxOk 4
      ⟨13471, 13983, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_65 :
    pcp117_odBoxOk 4
      ⟨13983, 15007, 512, 21, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_66 :
    pcp117_odBoxOk 4
      ⟨15007, 16031, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_67 :
    pcp117_odBoxOk 4
      ⟨16031, 17055, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_68 :
    pcp117_odBoxOk 4
      ⟨17055, 18079, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_69 :
    pcp117_odBoxOk 4
      ⟨18079, 19103, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_70 :
    pcp117_odBoxOk 4
      ⟨19103, 20127, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_71 :
    pcp117_odBoxOk 4
      ⟨20127, 21151, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_72 :
    pcp117_odBoxOk 4
      ⟨21151, 22175, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_73 :
    pcp117_odBoxOk 4
      ⟨22175, 23199, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od4_s1_74 :
    pcp117_odBoxOk 4
      ⟨23199, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp117_od4_s1_boxes : List OddFastBox :=
  [⟨3113, 3115, 512, 48, 13, 1, false⟩, ⟨3115, 3119, 512, 42, 13, 1, false⟩,
   ⟨3119, 3127, 512, 42, 13, 1, false⟩, ⟨3127, 3135, 512, 42, 12, 1, false⟩,
   ⟨3135, 3151, 512, 42, 12, 1, false⟩, ⟨3151, 3167, 512, 42, 11, 1, false⟩,
   ⟨3167, 3183, 512, 42, 10, 1, false⟩, ⟨3183, 3199, 512, 42, 10, 1, false⟩,
   ⟨3199, 3231, 512, 42, 11, 1, false⟩, ⟨3231, 3263, 512, 42, 10, 1, false⟩,
   ⟨3263, 3295, 512, 42, 9, 1, false⟩, ⟨3295, 3327, 512, 42, 9, 1, false⟩,
   ⟨3327, 3359, 512, 42, 8, 1, false⟩, ⟨3359, 3423, 512, 42, 11, 1, false⟩,
   ⟨3423, 3487, 512, 42, 9, 1, false⟩, ⟨3487, 3551, 512, 42, 8, 1, false⟩,
   ⟨3551, 3615, 512, 42, 8, 1, false⟩, ⟨3615, 3679, 512, 41, 7, 1, false⟩,
   ⟨3679, 3743, 512, 41, 7, 1, false⟩, ⟨3743, 3807, 512, 41, 7, 1, false⟩,
   ⟨3807, 3871, 512, 41, 7, 1, false⟩, ⟨3871, 3935, 512, 41, 7, 1, false⟩,
   ⟨3935, 3999, 512, 41, 7, 1, false⟩, ⟨3999, 4063, 512, 41, 7, 1, false⟩,
   ⟨4063, 4127, 512, 41, 6, 1, false⟩, ⟨4127, 4255, 512, 40, 9, 1, false⟩,
   ⟨4255, 4383, 512, 40, 8, 1, false⟩, ⟨4383, 4511, 512, 40, 8, 1, false⟩,
   ⟨4511, 4639, 512, 40, 7, 1, false⟩, ⟨4639, 4767, 512, 39, 7, 1, false⟩,
   ⟨4767, 4895, 512, 39, 7, 1, false⟩, ⟨4895, 5023, 512, 39, 7, 1, false⟩,
   ⟨5023, 5151, 512, 39, 7, 1, false⟩, ⟨5151, 5279, 512, 38, 7, 1, false⟩,
   ⟨5279, 5407, 512, 38, 7, 1, false⟩, ⟨5407, 5535, 512, 38, 7, 1, false⟩,
   ⟨5535, 5663, 512, 38, 6, 1, false⟩, ⟨5663, 5791, 512, 37, 6, 1, false⟩,
   ⟨5791, 5919, 512, 37, 6, 1, false⟩, ⟨5919, 6047, 512, 37, 6, 1, false⟩,
   ⟨6047, 6175, 512, 37, 6, 1, false⟩, ⟨6175, 6303, 512, 36, 6, 1, false⟩,
   ⟨6303, 6431, 512, 36, 5, 1, false⟩, ⟨6431, 6559, 512, 36, 5, 1, false⟩,
   ⟨6559, 6687, 512, 36, 5, 1, false⟩, ⟨6687, 6815, 512, 35, 5, 1, false⟩,
   ⟨6815, 7071, 512, 35, 8, 1, false⟩, ⟨7071, 7327, 512, 35, 7, 1, false⟩,
   ⟨7327, 7583, 512, 34, 6, 1, false⟩, ⟨7583, 7839, 512, 34, 6, 1, false⟩,
   ⟨7839, 8095, 512, 33, 5, 1, false⟩, ⟨8095, 8351, 512, 33, 5, 1, false⟩,
   ⟨8351, 8607, 512, 32, 5, 1, false⟩, ⟨8607, 8863, 512, 32, 5, 1, false⟩,
   ⟨8863, 9119, 512, 31, 6, 0, false⟩, ⟨9119, 9375, 512, 31, 5, 0, false⟩,
   ⟨9375, 9887, 512, 30, 7, 1, false⟩, ⟨9887, 10399, 512, 29, 6, 1, false⟩,
   ⟨10399, 10911, 512, 28, 6, 0, false⟩, ⟨10911, 11423, 512, 27, 5, 0, false⟩,
   ⟨11423, 11935, 512, 26, 5, 0, false⟩, ⟨11935, 12447, 512, 25, 5, 0, false⟩,
   ⟨12447, 12959, 512, 24, 4, 0, false⟩, ⟨12959, 13471, 512, 23, 4, 0, false⟩,
   ⟨13471, 13983, 512, 22, 4, 0, false⟩, ⟨13983, 15007, 512, 21, 8, 0, false⟩,
   ⟨15007, 16031, 512, 19, 6, 0, false⟩, ⟨16031, 17055, 512, 17, 5, 0, false⟩,
   ⟨17055, 18079, 512, 15, 5, 0, false⟩, ⟨18079, 19103, 512, 13, 5, 0, false⟩,
   ⟨19103, 20127, 512, 11, 4, 0, false⟩, ⟨20127, 21151, 512, 9, 4, 0, false⟩,
   ⟨21151, 22175, 512, 7, 4, 0, false⟩, ⟨22175, 23199, 512, 5, 4, 0, false⟩,
   ⟨23199, 24576, 512, 3, 3, 0, false⟩]
theorem pcp117_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 4 48 1 24576 512 3113 512 pcp117_od4_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od4_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od4_s1 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 4
        3113 512 24576 512) :=
  pcp117_oddSeg 4 3113 512 (by decide) 24576 512 (by decide)
    pcp117_od4_s1_boxes rfl pcp117_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
