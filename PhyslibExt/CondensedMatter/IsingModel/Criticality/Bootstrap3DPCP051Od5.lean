/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Odd Continuum Chunk 5 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_od5_s0_0 :
    pcp051_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_1 :
    pcp051_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_2 :
    pcp051_odBoxOk 5
      ⟨196, 197, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_3 :
    pcp051_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_4 :
    pcp051_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_5 :
    pcp051_odBoxOk 5
      ⟨199, 200, 32, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_6 :
    pcp051_odBoxOk 5
      ⟨400, 401, 64, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_7 :
    pcp051_odBoxOk 5
      ⟨401, 402, 64, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_8 :
    pcp051_odBoxOk 5
      ⟨402, 403, 64, 42, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_9 :
    pcp051_odBoxOk 5
      ⟨806, 807, 128, 42, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s0_10 :
    pcp051_odBoxOk 5
      ⟨3228, 3229, 512, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp051_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 11, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨199, 200, 32, 42, 14, 1, true⟩, ⟨400, 401, 64, 42, 12, 1, true⟩,
   ⟨401, 402, 64, 42, 14, 1, true⟩, ⟨402, 403, 64, 42, 16, 5, true⟩,
   ⟨806, 807, 128, 42, 17, 4, true⟩, ⟨3228, 3229, 512, 48, 16, 5, true⟩]
theorem pcp051_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 5 48 1 3229 512 96 16 pcp051_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od5_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 5
        96 16 3229 512) :=
  pcp051_oddSeg 5 96 16 (by decide) 3229 512 (by decide)
    pcp051_od5_s0_boxes rfl pcp051_od5_s0_ok

theorem pcp051_od5_s1_0 :
    pcp051_odBoxOk 5
      ⟨3277, 3279, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_1 :
    pcp051_odBoxOk 5
      ⟨3279, 3283, 512, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_2 :
    pcp051_odBoxOk 5
      ⟨3283, 3291, 512, 42, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_3 :
    pcp051_odBoxOk 5
      ⟨3291, 3299, 512, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_4 :
    pcp051_odBoxOk 5
      ⟨3299, 3307, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_5 :
    pcp051_odBoxOk 5
      ⟨3307, 3315, 512, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_6 :
    pcp051_odBoxOk 5
      ⟨3315, 3323, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_7 :
    pcp051_odBoxOk 5
      ⟨3323, 3331, 512, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_8 :
    pcp051_odBoxOk 5
      ⟨3331, 3339, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_9 :
    pcp051_odBoxOk 5
      ⟨3339, 3347, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_10 :
    pcp051_odBoxOk 5
      ⟨3347, 3355, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_11 :
    pcp051_odBoxOk 5
      ⟨3355, 3363, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_12 :
    pcp051_odBoxOk 5
      ⟨3363, 3371, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_13 :
    pcp051_odBoxOk 5
      ⟨3371, 3379, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_14 :
    pcp051_odBoxOk 5
      ⟨3379, 3387, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_15 :
    pcp051_odBoxOk 5
      ⟨3387, 3395, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_16 :
    pcp051_odBoxOk 5
      ⟨3395, 3403, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_17 :
    pcp051_odBoxOk 5
      ⟨3403, 3411, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_18 :
    pcp051_odBoxOk 5
      ⟨3411, 3419, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_19 :
    pcp051_odBoxOk 5
      ⟨3419, 3427, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_20 :
    pcp051_odBoxOk 5
      ⟨3427, 3435, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_21 :
    pcp051_odBoxOk 5
      ⟨3435, 3443, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_22 :
    pcp051_odBoxOk 5
      ⟨3443, 3451, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_23 :
    pcp051_odBoxOk 5
      ⟨3451, 3459, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_24 :
    pcp051_odBoxOk 5
      ⟨3459, 3467, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_25 :
    pcp051_odBoxOk 5
      ⟨3467, 3475, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_26 :
    pcp051_odBoxOk 5
      ⟨3475, 3483, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_27 :
    pcp051_odBoxOk 5
      ⟨3483, 3491, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_28 :
    pcp051_odBoxOk 5
      ⟨3491, 3499, 512, 42, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_29 :
    pcp051_odBoxOk 5
      ⟨3499, 3503, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_30 :
    pcp051_odBoxOk 5
      ⟨3503, 3507, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_31 :
    pcp051_odBoxOk 5
      ⟨3507, 3511, 512, 42, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_32 :
    pcp051_odBoxOk 5
      ⟨3511, 3513, 512, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_33 :
    pcp051_odBoxOk 5
      ⟨3513, 3514, 512, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s1_34 :
    pcp051_odBoxOk 5
      ⟨3514, 3515, 512, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp051_od5_s1_boxes : List OddFastBox :=
  [⟨3277, 3279, 512, 48, 14, 4, true⟩, ⟨3279, 3283, 512, 42, 14, 4, true⟩,
   ⟨3283, 3291, 512, 42, 15, 4, true⟩, ⟨3291, 3299, 512, 42, 14, 1, true⟩,
   ⟨3299, 3307, 512, 42, 13, 1, true⟩, ⟨3307, 3315, 512, 42, 13, 1, true⟩,
   ⟨3315, 3323, 512, 42, 12, 1, true⟩, ⟨3323, 3331, 512, 42, 12, 1, true⟩,
   ⟨3331, 3339, 512, 42, 12, 1, false⟩, ⟨3339, 3347, 512, 42, 12, 1, false⟩,
   ⟨3347, 3355, 512, 42, 12, 1, false⟩, ⟨3355, 3363, 512, 42, 12, 1, false⟩,
   ⟨3363, 3371, 512, 42, 12, 1, false⟩, ⟨3371, 3379, 512, 42, 12, 1, false⟩,
   ⟨3379, 3387, 512, 42, 12, 1, false⟩, ⟨3387, 3395, 512, 42, 12, 1, false⟩,
   ⟨3395, 3403, 512, 42, 12, 1, false⟩, ⟨3403, 3411, 512, 42, 12, 1, false⟩,
   ⟨3411, 3419, 512, 42, 12, 1, false⟩, ⟨3419, 3427, 512, 42, 12, 1, false⟩,
   ⟨3427, 3435, 512, 42, 12, 1, false⟩, ⟨3435, 3443, 512, 42, 12, 1, false⟩,
   ⟨3443, 3451, 512, 42, 12, 1, false⟩, ⟨3451, 3459, 512, 42, 12, 1, false⟩,
   ⟨3459, 3467, 512, 42, 12, 1, false⟩, ⟨3467, 3475, 512, 42, 12, 1, false⟩,
   ⟨3475, 3483, 512, 42, 13, 1, false⟩, ⟨3483, 3491, 512, 42, 14, 1, false⟩,
   ⟨3491, 3499, 512, 42, 16, 2, false⟩, ⟨3499, 3503, 512, 42, 14, 1, false⟩,
   ⟨3503, 3507, 512, 42, 14, 1, false⟩, ⟨3507, 3511, 512, 42, 17, 1, false⟩,
   ⟨3511, 3513, 512, 48, 17, 1, false⟩, ⟨3513, 3514, 512, 48, 15, 2, false⟩,
   ⟨3514, 3515, 512, 48, 16, 2, false⟩]
theorem pcp051_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 5 48 1 3515 512 3277 512 pcp051_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s1_34 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od5_s1 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 5
        3277 512 3515 512) :=
  pcp051_oddSeg 5 3277 512 (by decide) 3515 512 (by decide)
    pcp051_od5_s1_boxes rfl pcp051_od5_s1_ok

theorem pcp051_od5_s2_0 :
    pcp051_odBoxOk 5
      ⟨3563, 3565, 512, 48, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_1 :
    pcp051_odBoxOk 5
      ⟨3565, 3569, 512, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_2 :
    pcp051_odBoxOk 5
      ⟨3569, 3573, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_3 :
    pcp051_odBoxOk 5
      ⟨3573, 3581, 512, 42, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_4 :
    pcp051_odBoxOk 5
      ⟨3581, 3589, 512, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_5 :
    pcp051_odBoxOk 5
      ⟨3589, 3597, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_6 :
    pcp051_odBoxOk 5
      ⟨3597, 3605, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_7 :
    pcp051_odBoxOk 5
      ⟨3605, 3613, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_8 :
    pcp051_odBoxOk 5
      ⟨3613, 3629, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_9 :
    pcp051_odBoxOk 5
      ⟨3629, 3645, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_10 :
    pcp051_odBoxOk 5
      ⟨3645, 3661, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_11 :
    pcp051_odBoxOk 5
      ⟨3661, 3677, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_12 :
    pcp051_odBoxOk 5
      ⟨3677, 3693, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_13 :
    pcp051_odBoxOk 5
      ⟨3693, 3709, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_14 :
    pcp051_odBoxOk 5
      ⟨3709, 3741, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_15 :
    pcp051_odBoxOk 5
      ⟨3741, 3773, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_16 :
    pcp051_odBoxOk 5
      ⟨3773, 3805, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_17 :
    pcp051_odBoxOk 5
      ⟨3805, 3837, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_18 :
    pcp051_odBoxOk 5
      ⟨3837, 3869, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_19 :
    pcp051_odBoxOk 5
      ⟨3869, 3901, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_20 :
    pcp051_odBoxOk 5
      ⟨3901, 3965, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_21 :
    pcp051_odBoxOk 5
      ⟨3965, 4029, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_22 :
    pcp051_odBoxOk 5
      ⟨4029, 4093, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_23 :
    pcp051_odBoxOk 5
      ⟨4093, 4157, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_24 :
    pcp051_odBoxOk 5
      ⟨4157, 4221, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_25 :
    pcp051_odBoxOk 5
      ⟨4221, 4285, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_26 :
    pcp051_odBoxOk 5
      ⟨4285, 4349, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_27 :
    pcp051_odBoxOk 5
      ⟨4349, 4477, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_28 :
    pcp051_odBoxOk 5
      ⟨4477, 4605, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_29 :
    pcp051_odBoxOk 5
      ⟨4605, 4733, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_30 :
    pcp051_odBoxOk 5
      ⟨4733, 4861, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_31 :
    pcp051_odBoxOk 5
      ⟨4861, 4989, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_32 :
    pcp051_odBoxOk 5
      ⟨4989, 5117, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_33 :
    pcp051_odBoxOk 5
      ⟨5117, 5245, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_34 :
    pcp051_odBoxOk 5
      ⟨5245, 5373, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_35 :
    pcp051_odBoxOk 5
      ⟨5373, 5629, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_36 :
    pcp051_odBoxOk 5
      ⟨5629, 5885, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_37 :
    pcp051_odBoxOk 5
      ⟨5885, 6141, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_38 :
    pcp051_odBoxOk 5
      ⟨6141, 6397, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_39 :
    pcp051_odBoxOk 5
      ⟨6397, 6653, 512, 36, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_40 :
    pcp051_odBoxOk 5
      ⟨6653, 6909, 512, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_41 :
    pcp051_odBoxOk 5
      ⟨6909, 7165, 512, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_42 :
    pcp051_odBoxOk 5
      ⟨7165, 7421, 512, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_43 :
    pcp051_odBoxOk 5
      ⟨7421, 7677, 512, 34, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_44 :
    pcp051_odBoxOk 5
      ⟨7677, 8189, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_45 :
    pcp051_odBoxOk 5
      ⟨8189, 8701, 512, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_46 :
    pcp051_odBoxOk 5
      ⟨8701, 9213, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_47 :
    pcp051_odBoxOk 5
      ⟨9213, 9725, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_48 :
    pcp051_odBoxOk 5
      ⟨9725, 10237, 512, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_49 :
    pcp051_odBoxOk 5
      ⟨10237, 10749, 512, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_50 :
    pcp051_odBoxOk 5
      ⟨10749, 11261, 512, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_51 :
    pcp051_odBoxOk 5
      ⟨11261, 11773, 512, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_52 :
    pcp051_odBoxOk 5
      ⟨11773, 12285, 512, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_53 :
    pcp051_odBoxOk 5
      ⟨12285, 12797, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_54 :
    pcp051_odBoxOk 5
      ⟨12797, 13309, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_55 :
    pcp051_odBoxOk 5
      ⟨13309, 14333, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_56 :
    pcp051_odBoxOk 5
      ⟨14333, 15357, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_57 :
    pcp051_odBoxOk 5
      ⟨15357, 16381, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_58 :
    pcp051_odBoxOk 5
      ⟨16381, 17405, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_59 :
    pcp051_odBoxOk 5
      ⟨17405, 18429, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_60 :
    pcp051_odBoxOk 5
      ⟨18429, 19453, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_61 :
    pcp051_odBoxOk 5
      ⟨19453, 20477, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_62 :
    pcp051_odBoxOk 5
      ⟨20477, 21501, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_63 :
    pcp051_odBoxOk 5
      ⟨21501, 22525, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_64 :
    pcp051_odBoxOk 5
      ⟨22525, 23549, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od5_s2_65 :
    pcp051_odBoxOk 5
      ⟨23549, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od5_s2_boxes : List OddFastBox :=
  [⟨3563, 3565, 512, 48, 18, 1, false⟩, ⟨3565, 3569, 512, 42, 16, 1, false⟩,
   ⟨3569, 3573, 512, 42, 14, 1, false⟩, ⟨3573, 3581, 512, 42, 15, 2, false⟩,
   ⟨3581, 3589, 512, 42, 13, 1, false⟩, ⟨3589, 3597, 512, 41, 12, 1, false⟩,
   ⟨3597, 3605, 512, 41, 12, 1, false⟩, ⟨3605, 3613, 512, 41, 11, 1, false⟩,
   ⟨3613, 3629, 512, 41, 13, 1, false⟩, ⟨3629, 3645, 512, 41, 12, 1, false⟩,
   ⟨3645, 3661, 512, 41, 11, 1, false⟩, ⟨3661, 3677, 512, 41, 10, 1, false⟩,
   ⟨3677, 3693, 512, 41, 10, 1, false⟩, ⟨3693, 3709, 512, 41, 10, 1, false⟩,
   ⟨3709, 3741, 512, 41, 11, 1, false⟩, ⟨3741, 3773, 512, 41, 10, 1, false⟩,
   ⟨3773, 3805, 512, 41, 9, 1, false⟩, ⟨3805, 3837, 512, 41, 9, 1, false⟩,
   ⟨3837, 3869, 512, 41, 8, 1, false⟩, ⟨3869, 3901, 512, 41, 8, 1, false⟩,
   ⟨3901, 3965, 512, 41, 10, 1, false⟩, ⟨3965, 4029, 512, 41, 9, 1, false⟩,
   ⟨4029, 4093, 512, 41, 8, 1, false⟩, ⟨4093, 4157, 512, 41, 7, 1, false⟩,
   ⟨4157, 4221, 512, 40, 7, 1, false⟩, ⟨4221, 4285, 512, 40, 7, 1, false⟩,
   ⟨4285, 4349, 512, 40, 6, 1, false⟩, ⟨4349, 4477, 512, 40, 9, 1, false⟩,
   ⟨4477, 4605, 512, 40, 7, 1, false⟩, ⟨4605, 4733, 512, 40, 7, 1, false⟩,
   ⟨4733, 4861, 512, 39, 6, 1, false⟩, ⟨4861, 4989, 512, 39, 6, 1, false⟩,
   ⟨4989, 5117, 512, 39, 6, 1, false⟩, ⟨5117, 5245, 512, 39, 5, 1, false⟩,
   ⟨5245, 5373, 512, 38, 5, 1, false⟩, ⟨5373, 5629, 512, 38, 7, 1, false⟩,
   ⟨5629, 5885, 512, 38, 6, 1, false⟩, ⟨5885, 6141, 512, 37, 6, 1, false⟩,
   ⟨6141, 6397, 512, 37, 5, 1, false⟩, ⟨6397, 6653, 512, 36, 6, 0, false⟩,
   ⟨6653, 6909, 512, 36, 5, 0, false⟩, ⟨6909, 7165, 512, 35, 4, 0, false⟩,
   ⟨7165, 7421, 512, 35, 4, 0, false⟩, ⟨7421, 7677, 512, 34, 4, 0, false⟩,
   ⟨7677, 8189, 512, 34, 8, 1, false⟩, ⟨8189, 8701, 512, 33, 6, 0, false⟩,
   ⟨8701, 9213, 512, 32, 5, 0, false⟩, ⟨9213, 9725, 512, 31, 5, 0, false⟩,
   ⟨9725, 10237, 512, 30, 4, 0, false⟩, ⟨10237, 10749, 512, 29, 4, 0, false⟩,
   ⟨10749, 11261, 512, 28, 4, 0, false⟩, ⟨11261, 11773, 512, 27, 4, 0, false⟩,
   ⟨11773, 12285, 512, 26, 4, 0, false⟩, ⟨12285, 12797, 512, 25, 4, 0, false⟩,
   ⟨12797, 13309, 512, 24, 4, 0, false⟩, ⟨13309, 14333, 512, 23, 6, 0, false⟩,
   ⟨14333, 15357, 512, 21, 5, 0, false⟩, ⟨15357, 16381, 512, 19, 5, 0, false⟩,
   ⟨16381, 17405, 512, 17, 5, 0, false⟩, ⟨17405, 18429, 512, 15, 4, 0, false⟩,
   ⟨18429, 19453, 512, 13, 4, 0, false⟩, ⟨19453, 20477, 512, 11, 4, 0, false⟩,
   ⟨20477, 21501, 512, 9, 4, 0, false⟩, ⟨21501, 22525, 512, 7, 4, 0, false⟩,
   ⟨22525, 23549, 512, 5, 4, 0, false⟩, ⟨23549, 24576, 512, 3, 3, 0, false⟩]
theorem pcp051_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 5 48 1 24576 512 3563 512 pcp051_od5_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od5_s2_65 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od5_s2 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 5
        3563 512 24576 512) :=
  pcp051_oddSeg 5 3563 512 (by decide) 24576 512 (by decide)
    pcp051_od5_s2_boxes rfl pcp051_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
