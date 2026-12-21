/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP064Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[63/50,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp064_od6_s0_0 :
    pcp064_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od6_s0_1 :
    pcp064_odBoxOk 6
      ⟨113, 114, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od6_s0_2 :
    pcp064_odBoxOk 6
      ⟨228, 229, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od6_s0_3 :
    pcp064_odBoxOk 6
      ⟨229, 230, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od6_s0_4 :
    pcp064_odBoxOk 6
      ⟨230, 231, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp064_od6_s0_5 :
    pcp064_odBoxOk 6
      ⟨231, 232, 32, 41, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp064_od6_s0_6 :
    pcp064_odBoxOk 6
      ⟨464, 465, 64, 41, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp064_od6_s0_7 :
    pcp064_odBoxOk 6
      ⟨3720, 3721, 512, 47, 16, 4, true⟩ = true := by
  decide +kernel
def pcp064_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 12, 1, true⟩,
   ⟨228, 229, 32, 41, 11, 1, true⟩, ⟨229, 230, 32, 41, 11, 1, true⟩,
   ⟨230, 231, 32, 41, 12, 1, true⟩, ⟨231, 232, 32, 41, 15, 5, true⟩,
   ⟨464, 465, 64, 41, 15, 5, true⟩, ⟨3720, 3721, 512, 47, 16, 4, true⟩]
theorem pcp064_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 6 48 1 3721 512 112 16 pcp064_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od6_s0 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 6
        112 16 3721 512) :=
  pcp064_oddSeg 6 112 16 (by decide) 3721 512 (by decide)
    pcp064_od6_s0_boxes rfl pcp064_od6_s0_ok

theorem pcp064_od6_s1_0 :
    pcp064_odBoxOk 6
      ⟨3873, 3875, 512, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_1 :
    pcp064_odBoxOk 6
      ⟨3875, 3879, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_2 :
    pcp064_odBoxOk 6
      ⟨3879, 3887, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_3 :
    pcp064_odBoxOk 6
      ⟨3887, 3903, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_4 :
    pcp064_odBoxOk 6
      ⟨3903, 3919, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_5 :
    pcp064_odBoxOk 6
      ⟨3919, 3935, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_6 :
    pcp064_odBoxOk 6
      ⟨3935, 3951, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_7 :
    pcp064_odBoxOk 6
      ⟨3951, 3983, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_8 :
    pcp064_odBoxOk 6
      ⟨3983, 4015, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_9 :
    pcp064_odBoxOk 6
      ⟨4015, 4047, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_10 :
    pcp064_odBoxOk 6
      ⟨4047, 4079, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_11 :
    pcp064_odBoxOk 6
      ⟨4079, 4111, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_12 :
    pcp064_odBoxOk 6
      ⟨4111, 4143, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_13 :
    pcp064_odBoxOk 6
      ⟨4143, 4207, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_14 :
    pcp064_odBoxOk 6
      ⟨4207, 4271, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_15 :
    pcp064_odBoxOk 6
      ⟨4271, 4335, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_16 :
    pcp064_odBoxOk 6
      ⟨4335, 4399, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_17 :
    pcp064_odBoxOk 6
      ⟨4399, 4463, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_18 :
    pcp064_odBoxOk 6
      ⟨4463, 4527, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_19 :
    pcp064_odBoxOk 6
      ⟨4527, 4591, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_20 :
    pcp064_odBoxOk 6
      ⟨4591, 4655, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_21 :
    pcp064_odBoxOk 6
      ⟨4655, 4783, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_22 :
    pcp064_odBoxOk 6
      ⟨4783, 4911, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_23 :
    pcp064_odBoxOk 6
      ⟨4911, 5039, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_24 :
    pcp064_odBoxOk 6
      ⟨5039, 5167, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_25 :
    pcp064_odBoxOk 6
      ⟨5167, 5295, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_26 :
    pcp064_odBoxOk 6
      ⟨5295, 5423, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_27 :
    pcp064_odBoxOk 6
      ⟨5423, 5551, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_28 :
    pcp064_odBoxOk 6
      ⟨5551, 5807, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_29 :
    pcp064_odBoxOk 6
      ⟨5807, 6063, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_30 :
    pcp064_odBoxOk 6
      ⟨6063, 6319, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_31 :
    pcp064_odBoxOk 6
      ⟨6319, 6575, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_32 :
    pcp064_odBoxOk 6
      ⟨6575, 6831, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_33 :
    pcp064_odBoxOk 6
      ⟨6831, 7087, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_34 :
    pcp064_odBoxOk 6
      ⟨7087, 7343, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_35 :
    pcp064_odBoxOk 6
      ⟨7343, 7855, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_36 :
    pcp064_odBoxOk 6
      ⟨7855, 8367, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_37 :
    pcp064_odBoxOk 6
      ⟨8367, 8879, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_38 :
    pcp064_odBoxOk 6
      ⟨8879, 9391, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_39 :
    pcp064_odBoxOk 6
      ⟨9391, 9903, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_40 :
    pcp064_odBoxOk 6
      ⟨9903, 10415, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_41 :
    pcp064_odBoxOk 6
      ⟨10415, 10927, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_42 :
    pcp064_odBoxOk 6
      ⟨10927, 11951, 512, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_43 :
    pcp064_odBoxOk 6
      ⟨11951, 12975, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_44 :
    pcp064_odBoxOk 6
      ⟨12975, 13999, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_45 :
    pcp064_odBoxOk 6
      ⟨13999, 15023, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_46 :
    pcp064_odBoxOk 6
      ⟨15023, 16047, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_47 :
    pcp064_odBoxOk 6
      ⟨16047, 17071, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_48 :
    pcp064_odBoxOk 6
      ⟨17071, 18095, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_49 :
    pcp064_odBoxOk 6
      ⟨18095, 20143, 512, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_50 :
    pcp064_odBoxOk 6
      ⟨20143, 22191, 512, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_51 :
    pcp064_odBoxOk 6
      ⟨22191, 24239, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp064_od6_s1_52 :
    pcp064_odBoxOk 6
      ⟨24239, 24576, 512, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp064_od6_s1_boxes : List OddFastBox :=
  [⟨3873, 3875, 512, 47, 13, 1, false⟩, ⟨3875, 3879, 512, 41, 13, 1, false⟩,
   ⟨3879, 3887, 512, 41, 13, 1, false⟩, ⟨3887, 3903, 512, 41, 15, 1, false⟩,
   ⟨3903, 3919, 512, 41, 11, 1, false⟩, ⟨3919, 3935, 512, 41, 11, 1, false⟩,
   ⟨3935, 3951, 512, 41, 10, 1, false⟩, ⟨3951, 3983, 512, 41, 13, 1, false⟩,
   ⟨3983, 4015, 512, 41, 10, 1, false⟩, ⟨4015, 4047, 512, 41, 10, 1, false⟩,
   ⟨4047, 4079, 512, 41, 9, 1, false⟩, ⟨4079, 4111, 512, 41, 9, 1, false⟩,
   ⟨4111, 4143, 512, 40, 9, 1, false⟩, ⟨4143, 4207, 512, 40, 11, 1, false⟩,
   ⟨4207, 4271, 512, 40, 9, 1, false⟩, ⟨4271, 4335, 512, 40, 8, 1, false⟩,
   ⟨4335, 4399, 512, 40, 8, 1, false⟩, ⟨4399, 4463, 512, 40, 8, 1, false⟩,
   ⟨4463, 4527, 512, 40, 7, 1, false⟩, ⟨4527, 4591, 512, 40, 7, 1, false⟩,
   ⟨4591, 4655, 512, 40, 7, 1, false⟩, ⟨4655, 4783, 512, 39, 9, 1, false⟩,
   ⟨4783, 4911, 512, 39, 8, 1, false⟩, ⟨4911, 5039, 512, 39, 7, 1, false⟩,
   ⟨5039, 5167, 512, 39, 7, 1, false⟩, ⟨5167, 5295, 512, 38, 7, 1, false⟩,
   ⟨5295, 5423, 512, 38, 6, 1, false⟩, ⟨5423, 5551, 512, 38, 6, 1, false⟩,
   ⟨5551, 5807, 512, 38, 9, 1, false⟩, ⟨5807, 6063, 512, 37, 7, 1, false⟩,
   ⟨6063, 6319, 512, 37, 7, 1, false⟩, ⟨6319, 6575, 512, 36, 6, 1, false⟩,
   ⟨6575, 6831, 512, 36, 6, 1, false⟩, ⟨6831, 7087, 512, 35, 5, 1, false⟩,
   ⟨7087, 7343, 512, 35, 5, 1, false⟩, ⟨7343, 7855, 512, 34, 8, 1, false⟩,
   ⟨7855, 8367, 512, 33, 6, 1, false⟩, ⟨8367, 8879, 512, 32, 6, 1, false⟩,
   ⟨8879, 9391, 512, 31, 5, 1, false⟩, ⟨9391, 9903, 512, 30, 5, 1, false⟩,
   ⟨9903, 10415, 512, 29, 6, 0, false⟩, ⟨10415, 10927, 512, 28, 5, 0, false⟩,
   ⟨10927, 11951, 512, 27, 7, 1, false⟩, ⟨11951, 12975, 512, 25, 6, 0, false⟩,
   ⟨12975, 13999, 512, 23, 6, 0, false⟩, ⟨13999, 15023, 512, 21, 5, 0, false⟩,
   ⟨15023, 16047, 512, 19, 5, 0, false⟩, ⟨16047, 17071, 512, 17, 5, 0, false⟩,
   ⟨17071, 18095, 512, 15, 5, 0, false⟩, ⟨18095, 20143, 512, 13, 7, 0, false⟩,
   ⟨20143, 22191, 512, 9, 6, 0, false⟩, ⟨22191, 24239, 512, 5, 4, 0, false⟩,
   ⟨24239, 24576, 512, 1, 1, 0, false⟩]
theorem pcp064_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp064_pPos pcp064_pNeg pcp064_pPosCol pcp064_pNegCol
      515 517 1260 1270 1000 6 48 1 24576 512 3873 512 pcp064_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp064_od6_s1_52 <|
  checkOddSegFast_nil (by decide)

theorem pcp064_od6_s1 :
    OnRect 515 517 1260 1270 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp064_alpha 48 1 6
        3873 512 24576 512) :=
  pcp064_oddSeg 6 3873 512 (by decide) 24576 512 (by decide)
    pcp064_od6_s1_boxes rfl pcp064_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
