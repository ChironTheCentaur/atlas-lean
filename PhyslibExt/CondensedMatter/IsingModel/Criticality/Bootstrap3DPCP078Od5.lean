/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP078Core

/-!
# Parent Odd Continuum Chunk 5 for `[1021/2000,64/125]x[103/80,519/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp078_od5_s0_0 :
    pcp078_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_1 :
    pcp078_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_2 :
    pcp078_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_3 :
    pcp078_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_4 :
    pcp078_odBoxOk 5
      ⟨100, 101, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_5 :
    pcp078_odBoxOk 5
      ⟨101, 102, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_6 :
    pcp078_odBoxOk 5
      ⟨204, 205, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_7 :
    pcp078_odBoxOk 5
      ⟨205, 206, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_8 :
    pcp078_odBoxOk 5
      ⟨206, 207, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_9 :
    pcp078_odBoxOk 5
      ⟨207, 208, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_10 :
    pcp078_odBoxOk 5
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_11 :
    pcp078_odBoxOk 5
      ⟨209, 210, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_12 :
    pcp078_odBoxOk 5
      ⟨210, 211, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_13 :
    pcp078_odBoxOk 5
      ⟨211, 212, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_14 :
    pcp078_odBoxOk 5
      ⟨424, 425, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_15 :
    pcp078_odBoxOk 5
      ⟨425, 426, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_16 :
    pcp078_odBoxOk 5
      ⟨426, 427, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_17 :
    pcp078_odBoxOk 5
      ⟨427, 428, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_18 :
    pcp078_odBoxOk 5
      ⟨428, 429, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_19 :
    pcp078_odBoxOk 5
      ⟨429, 430, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_20 :
    pcp078_odBoxOk 5
      ⟨430, 431, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_21 :
    pcp078_odBoxOk 5
      ⟨862, 863, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_22 :
    pcp078_odBoxOk 5
      ⟨863, 864, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_23 :
    pcp078_odBoxOk 5
      ⟨864, 865, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_24 :
    pcp078_odBoxOk 5
      ⟨1730, 1731, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_25 :
    pcp078_odBoxOk 5
      ⟨1731, 1732, 256, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s0_26 :
    pcp078_odBoxOk 5
      ⟨3464, 3465, 512, 48, 18, 2, false⟩ = true := by
  decide +kernel
def pcp078_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 9, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 10, 1, true⟩, ⟨100, 101, 16, 42, 11, 1, true⟩,
   ⟨101, 102, 16, 42, 11, 1, true⟩, ⟨204, 205, 32, 42, 10, 1, true⟩,
   ⟨205, 206, 32, 42, 10, 1, true⟩, ⟨206, 207, 32, 42, 11, 1, true⟩,
   ⟨207, 208, 32, 42, 11, 1, true⟩, ⟨208, 209, 32, 42, 11, 1, false⟩,
   ⟨209, 210, 32, 42, 12, 1, false⟩, ⟨210, 211, 32, 42, 12, 1, false⟩,
   ⟨211, 212, 32, 42, 13, 1, false⟩, ⟨424, 425, 64, 42, 11, 1, false⟩,
   ⟨425, 426, 64, 42, 11, 1, false⟩, ⟨426, 427, 64, 42, 12, 1, false⟩,
   ⟨427, 428, 64, 42, 12, 1, false⟩, ⟨428, 429, 64, 42, 12, 1, false⟩,
   ⟨429, 430, 64, 42, 13, 1, false⟩, ⟨430, 431, 64, 42, 14, 1, false⟩,
   ⟨862, 863, 128, 42, 13, 1, false⟩, ⟨863, 864, 128, 42, 13, 1, false⟩,
   ⟨864, 865, 128, 42, 15, 1, false⟩, ⟨1730, 1731, 256, 48, 15, 1, false⟩,
   ⟨1731, 1732, 256, 48, 15, 2, false⟩, ⟨3464, 3465, 512, 48, 18, 2, false⟩]
theorem pcp078_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 5 48 1 3465 512 96 16 pcp078_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp078_od5_s0 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 5
        96 16 3465 512) :=
  pcp078_oddSeg 5 96 16 (by decide) 3465 512 (by decide)
    pcp078_od5_s0_boxes rfl pcp078_od5_s0_ok

theorem pcp078_od5_s1_0 :
    pcp078_odBoxOk 5
      ⟨3625, 3627, 512, 47, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_1 :
    pcp078_odBoxOk 5
      ⟨3627, 3631, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_2 :
    pcp078_odBoxOk 5
      ⟨3631, 3639, 512, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_3 :
    pcp078_odBoxOk 5
      ⟨3639, 3647, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_4 :
    pcp078_odBoxOk 5
      ⟨3647, 3655, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_5 :
    pcp078_odBoxOk 5
      ⟨3655, 3663, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_6 :
    pcp078_odBoxOk 5
      ⟨3663, 3679, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_7 :
    pcp078_odBoxOk 5
      ⟨3679, 3695, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_8 :
    pcp078_odBoxOk 5
      ⟨3695, 3711, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_9 :
    pcp078_odBoxOk 5
      ⟨3711, 3727, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_10 :
    pcp078_odBoxOk 5
      ⟨3727, 3743, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_11 :
    pcp078_odBoxOk 5
      ⟨3743, 3759, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_12 :
    pcp078_odBoxOk 5
      ⟨3759, 3775, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_13 :
    pcp078_odBoxOk 5
      ⟨3775, 3807, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_14 :
    pcp078_odBoxOk 5
      ⟨3807, 3839, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_15 :
    pcp078_odBoxOk 5
      ⟨3839, 3871, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_16 :
    pcp078_odBoxOk 5
      ⟨3871, 3903, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_17 :
    pcp078_odBoxOk 5
      ⟨3903, 3935, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_18 :
    pcp078_odBoxOk 5
      ⟨3935, 3967, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_19 :
    pcp078_odBoxOk 5
      ⟨3967, 3999, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_20 :
    pcp078_odBoxOk 5
      ⟨3999, 4031, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_21 :
    pcp078_odBoxOk 5
      ⟨4031, 4063, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_22 :
    pcp078_odBoxOk 5
      ⟨4063, 4127, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_23 :
    pcp078_odBoxOk 5
      ⟨4127, 4191, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_24 :
    pcp078_odBoxOk 5
      ⟨4191, 4255, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_25 :
    pcp078_odBoxOk 5
      ⟨4255, 4319, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_26 :
    pcp078_odBoxOk 5
      ⟨4319, 4383, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_27 :
    pcp078_odBoxOk 5
      ⟨4383, 4447, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_28 :
    pcp078_odBoxOk 5
      ⟨4447, 4511, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_29 :
    pcp078_odBoxOk 5
      ⟨4511, 4575, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_30 :
    pcp078_odBoxOk 5
      ⟨4575, 4639, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_31 :
    pcp078_odBoxOk 5
      ⟨4639, 4767, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_32 :
    pcp078_odBoxOk 5
      ⟨4767, 4895, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_33 :
    pcp078_odBoxOk 5
      ⟨4895, 5023, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_34 :
    pcp078_odBoxOk 5
      ⟨5023, 5151, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_35 :
    pcp078_odBoxOk 5
      ⟨5151, 5279, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_36 :
    pcp078_odBoxOk 5
      ⟨5279, 5407, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_37 :
    pcp078_odBoxOk 5
      ⟨5407, 5535, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_38 :
    pcp078_odBoxOk 5
      ⟨5535, 5663, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_39 :
    pcp078_odBoxOk 5
      ⟨5663, 5791, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_40 :
    pcp078_odBoxOk 5
      ⟨5791, 5919, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_41 :
    pcp078_odBoxOk 5
      ⟨5919, 6047, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_42 :
    pcp078_odBoxOk 5
      ⟨6047, 6303, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_43 :
    pcp078_odBoxOk 5
      ⟨6303, 6559, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_44 :
    pcp078_odBoxOk 5
      ⟨6559, 6815, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_45 :
    pcp078_odBoxOk 5
      ⟨6815, 7071, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_46 :
    pcp078_odBoxOk 5
      ⟨7071, 7327, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_47 :
    pcp078_odBoxOk 5
      ⟨7327, 7583, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_48 :
    pcp078_odBoxOk 5
      ⟨7583, 7839, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_49 :
    pcp078_odBoxOk 5
      ⟨7839, 8095, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_50 :
    pcp078_odBoxOk 5
      ⟨8095, 8351, 512, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_51 :
    pcp078_odBoxOk 5
      ⟨8351, 8607, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_52 :
    pcp078_odBoxOk 5
      ⟨8607, 8863, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_53 :
    pcp078_odBoxOk 5
      ⟨8863, 9375, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_54 :
    pcp078_odBoxOk 5
      ⟨9375, 9887, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_55 :
    pcp078_odBoxOk 5
      ⟨9887, 10399, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_56 :
    pcp078_odBoxOk 5
      ⟨10399, 10911, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_57 :
    pcp078_odBoxOk 5
      ⟨10911, 11423, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_58 :
    pcp078_odBoxOk 5
      ⟨11423, 11935, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_59 :
    pcp078_odBoxOk 5
      ⟨11935, 12447, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_60 :
    pcp078_odBoxOk 5
      ⟨12447, 12959, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_61 :
    pcp078_odBoxOk 5
      ⟨12959, 13471, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_62 :
    pcp078_odBoxOk 5
      ⟨13471, 13983, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_63 :
    pcp078_odBoxOk 5
      ⟨13983, 14495, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_64 :
    pcp078_odBoxOk 5
      ⟨14495, 15519, 512, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_65 :
    pcp078_odBoxOk 5
      ⟨15519, 16543, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_66 :
    pcp078_odBoxOk 5
      ⟨16543, 17567, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_67 :
    pcp078_odBoxOk 5
      ⟨17567, 18591, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_68 :
    pcp078_odBoxOk 5
      ⟨18591, 19615, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_69 :
    pcp078_odBoxOk 5
      ⟨19615, 20639, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_70 :
    pcp078_odBoxOk 5
      ⟨20639, 21663, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_71 :
    pcp078_odBoxOk 5
      ⟨21663, 22687, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_72 :
    pcp078_odBoxOk 5
      ⟨45374, 47263, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp078_od5_s1_73 :
    pcp078_odBoxOk 5
      ⟨47263, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp078_od5_s1_boxes : List OddFastBox :=
  [⟨3625, 3627, 512, 47, 14, 2, false⟩, ⟨3627, 3631, 512, 41, 15, 1, false⟩,
   ⟨3631, 3639, 512, 41, 14, 2, false⟩, ⟨3639, 3647, 512, 41, 13, 1, false⟩,
   ⟨3647, 3655, 512, 41, 12, 1, false⟩, ⟨3655, 3663, 512, 41, 11, 1, false⟩,
   ⟨3663, 3679, 512, 41, 14, 1, false⟩, ⟨3679, 3695, 512, 41, 11, 1, false⟩,
   ⟨3695, 3711, 512, 41, 11, 1, false⟩, ⟨3711, 3727, 512, 41, 10, 1, false⟩,
   ⟨3727, 3743, 512, 41, 10, 1, false⟩, ⟨3743, 3759, 512, 41, 10, 1, false⟩,
   ⟨3759, 3775, 512, 41, 9, 1, false⟩, ⟨3775, 3807, 512, 41, 12, 1, false⟩,
   ⟨3807, 3839, 512, 41, 10, 1, false⟩, ⟨3839, 3871, 512, 41, 9, 1, false⟩,
   ⟨3871, 3903, 512, 41, 9, 1, false⟩, ⟨3903, 3935, 512, 41, 9, 1, false⟩,
   ⟨3935, 3967, 512, 41, 8, 1, false⟩, ⟨3967, 3999, 512, 41, 8, 1, false⟩,
   ⟨3999, 4031, 512, 41, 8, 1, false⟩, ⟨4031, 4063, 512, 41, 7, 1, false⟩,
   ⟨4063, 4127, 512, 41, 9, 1, false⟩, ⟨4127, 4191, 512, 40, 8, 1, false⟩,
   ⟨4191, 4255, 512, 40, 8, 1, false⟩, ⟨4255, 4319, 512, 40, 7, 1, false⟩,
   ⟨4319, 4383, 512, 40, 7, 1, false⟩, ⟨4383, 4447, 512, 40, 7, 1, false⟩,
   ⟨4447, 4511, 512, 40, 7, 1, false⟩, ⟨4511, 4575, 512, 40, 6, 1, false⟩,
   ⟨4575, 4639, 512, 40, 6, 1, false⟩, ⟨4639, 4767, 512, 39, 10, 1, false⟩,
   ⟨4767, 4895, 512, 39, 7, 1, false⟩, ⟨4895, 5023, 512, 39, 7, 1, false⟩,
   ⟨5023, 5151, 512, 39, 6, 1, false⟩, ⟨5151, 5279, 512, 38, 6, 1, false⟩,
   ⟨5279, 5407, 512, 38, 6, 1, false⟩, ⟨5407, 5535, 512, 38, 5, 1, false⟩,
   ⟨5535, 5663, 512, 38, 5, 1, false⟩, ⟨5663, 5791, 512, 37, 5, 1, false⟩,
   ⟨5791, 5919, 512, 37, 5, 1, false⟩, ⟨5919, 6047, 512, 37, 5, 1, false⟩,
   ⟨6047, 6303, 512, 37, 7, 1, false⟩, ⟨6303, 6559, 512, 36, 6, 1, false⟩,
   ⟨6559, 6815, 512, 36, 6, 1, false⟩, ⟨6815, 7071, 512, 35, 5, 1, false⟩,
   ⟨7071, 7327, 512, 35, 5, 1, false⟩, ⟨7327, 7583, 512, 34, 5, 1, false⟩,
   ⟨7583, 7839, 512, 34, 5, 1, false⟩, ⟨7839, 8095, 512, 33, 5, 1, false⟩,
   ⟨8095, 8351, 512, 33, 4, 1, false⟩, ⟨8351, 8607, 512, 32, 5, 0, false⟩,
   ⟨8607, 8863, 512, 32, 5, 0, false⟩, ⟨8863, 9375, 512, 31, 7, 1, false⟩,
   ⟨9375, 9887, 512, 30, 6, 1, false⟩, ⟨9887, 10399, 512, 29, 6, 0, false⟩,
   ⟨10399, 10911, 512, 28, 5, 0, false⟩, ⟨10911, 11423, 512, 27, 5, 0, false⟩,
   ⟨11423, 11935, 512, 26, 5, 0, false⟩, ⟨11935, 12447, 512, 25, 4, 0, false⟩,
   ⟨12447, 12959, 512, 24, 4, 0, false⟩, ⟨12959, 13471, 512, 23, 4, 0, false⟩,
   ⟨13471, 13983, 512, 22, 4, 0, false⟩, ⟨13983, 14495, 512, 21, 4, 0, false⟩,
   ⟨14495, 15519, 512, 20, 6, 1, false⟩, ⟨15519, 16543, 512, 18, 6, 0, false⟩,
   ⟨16543, 17567, 512, 16, 5, 0, false⟩, ⟨17567, 18591, 512, 14, 5, 0, false⟩,
   ⟨18591, 19615, 512, 12, 5, 0, false⟩, ⟨19615, 20639, 512, 10, 4, 0, false⟩,
   ⟨20639, 21663, 512, 8, 4, 0, false⟩, ⟨21663, 22687, 512, 6, 4, 0, false⟩,
   ⟨45374, 47263, 1024, 4, 3, 0, false⟩, ⟨47263, 49152, 1024, 2, 2, 0, false⟩]
theorem pcp078_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp078_pPos pcp078_pNeg pcp078_pPosCol pcp078_pNegCol
      1021 1024 2575 2595 2000 5 48 1 49152 1024 3625 512 pcp078_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp078_od5_s1_73 <|
  checkOddSegFast_nil (by decide)

theorem pcp078_od5_s1 :
    OnRect 1021 1024 2575 2595 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp078_alpha 48 1 5
        3625 512 49152 1024) :=
  pcp078_oddSeg 5 3625 512 (by decide) 49152 1024 (by decide)
    pcp078_od5_s1_boxes rfl pcp078_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
