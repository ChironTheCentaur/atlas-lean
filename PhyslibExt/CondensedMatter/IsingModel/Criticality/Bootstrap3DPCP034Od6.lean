/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP034Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[33/25,133/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp034_od6_s0_0 :
    pcp034_odBoxOk 6
      ⟨112, 113, 16, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_1 :
    pcp034_odBoxOk 6
      ⟨113, 114, 16, 41, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_2 :
    pcp034_odBoxOk 6
      ⟨228, 229, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_3 :
    pcp034_odBoxOk 6
      ⟨229, 230, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_4 :
    pcp034_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_5 :
    pcp034_odBoxOk 6
      ⟨231, 232, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_6 :
    pcp034_odBoxOk 6
      ⟨232, 233, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_7 :
    pcp034_odBoxOk 6
      ⟨233, 234, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_8 :
    pcp034_odBoxOk 6
      ⟨234, 235, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_9 :
    pcp034_odBoxOk 6
      ⟨235, 236, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_10 :
    pcp034_odBoxOk 6
      ⟨236, 237, 32, 41, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_11 :
    pcp034_odBoxOk 6
      ⟨474, 475, 64, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_12 :
    pcp034_odBoxOk 6
      ⟨475, 476, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_13 :
    pcp034_odBoxOk 6
      ⟨476, 477, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_14 :
    pcp034_odBoxOk 6
      ⟨954, 955, 128, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_15 :
    pcp034_odBoxOk 6
      ⟨955, 956, 128, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_16 :
    pcp034_odBoxOk 6
      ⟨956, 957, 128, 41, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp034_od6_s0_17 :
    pcp034_odBoxOk 6
      ⟨3828, 3829, 512, 47, 15, 5, true⟩ = true := by
  decide +kernel
def pcp034_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 13, 4, true⟩, ⟨113, 114, 16, 41, 14, 1, true⟩,
   ⟨228, 229, 32, 41, 10, 1, true⟩, ⟨229, 230, 32, 41, 10, 1, true⟩,
   ⟨230, 231, 32, 41, 10, 1, true⟩, ⟨231, 232, 32, 41, 10, 1, true⟩,
   ⟨232, 233, 32, 41, 10, 1, true⟩, ⟨233, 234, 32, 41, 10, 1, true⟩,
   ⟨234, 235, 32, 41, 11, 1, true⟩, ⟨235, 236, 32, 41, 11, 1, true⟩,
   ⟨236, 237, 32, 41, 13, 4, true⟩, ⟨474, 475, 64, 41, 11, 1, true⟩,
   ⟨475, 476, 64, 41, 12, 1, true⟩, ⟨476, 477, 64, 41, 13, 1, true⟩,
   ⟨954, 955, 128, 41, 12, 1, true⟩, ⟨955, 956, 128, 41, 13, 1, true⟩,
   ⟨956, 957, 128, 41, 14, 5, true⟩, ⟨3828, 3829, 512, 47, 15, 5, true⟩]
theorem pcp034_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 6 48 1 3829 512 112 16 pcp034_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp034_od6_s0 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 6
        112 16 3829 512) :=
  pcp034_oddSeg 6 112 16 (by decide) 3829 512 (by decide)
    pcp034_od6_s0_boxes rfl pcp034_od6_s0_ok

theorem pcp034_od6_s1_0 :
    pcp034_odBoxOk 6
      ⟨3965, 3967, 512, 47, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_1 :
    pcp034_odBoxOk 6
      ⟨3967, 3971, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_2 :
    pcp034_odBoxOk 6
      ⟨3971, 3979, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_3 :
    pcp034_odBoxOk 6
      ⟨3979, 3987, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_4 :
    pcp034_odBoxOk 6
      ⟨3987, 3995, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_5 :
    pcp034_odBoxOk 6
      ⟨3995, 4003, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_6 :
    pcp034_odBoxOk 6
      ⟨4003, 4019, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_7 :
    pcp034_odBoxOk 6
      ⟨4019, 4035, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_8 :
    pcp034_odBoxOk 6
      ⟨4035, 4051, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_9 :
    pcp034_odBoxOk 6
      ⟨4051, 4067, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_10 :
    pcp034_odBoxOk 6
      ⟨4067, 4083, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_11 :
    pcp034_odBoxOk 6
      ⟨4083, 4099, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_12 :
    pcp034_odBoxOk 6
      ⟨4099, 4115, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_13 :
    pcp034_odBoxOk 6
      ⟨4115, 4131, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_14 :
    pcp034_odBoxOk 6
      ⟨4131, 4147, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_15 :
    pcp034_odBoxOk 6
      ⟨4147, 4179, 512, 40, 13, 2, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_16 :
    pcp034_odBoxOk 6
      ⟨4179, 4211, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_17 :
    pcp034_odBoxOk 6
      ⟨4211, 4243, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_18 :
    pcp034_odBoxOk 6
      ⟨4243, 4275, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_19 :
    pcp034_odBoxOk 6
      ⟨4275, 4307, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_20 :
    pcp034_odBoxOk 6
      ⟨4307, 4339, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_21 :
    pcp034_odBoxOk 6
      ⟨4339, 4371, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_22 :
    pcp034_odBoxOk 6
      ⟨4371, 4403, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_23 :
    pcp034_odBoxOk 6
      ⟨4403, 4435, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_24 :
    pcp034_odBoxOk 6
      ⟨4435, 4467, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_25 :
    pcp034_odBoxOk 6
      ⟨4467, 4499, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_26 :
    pcp034_odBoxOk 6
      ⟨4499, 4531, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_27 :
    pcp034_odBoxOk 6
      ⟨4531, 4563, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_28 :
    pcp034_odBoxOk 6
      ⟨4563, 4595, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_29 :
    pcp034_odBoxOk 6
      ⟨4595, 4627, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_30 :
    pcp034_odBoxOk 6
      ⟨4627, 4659, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_31 :
    pcp034_odBoxOk 6
      ⟨4659, 4691, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_32 :
    pcp034_odBoxOk 6
      ⟨4691, 4723, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_33 :
    pcp034_odBoxOk 6
      ⟨4723, 4755, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_34 :
    pcp034_odBoxOk 6
      ⟨4755, 4787, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_35 :
    pcp034_odBoxOk 6
      ⟨4787, 4851, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_36 :
    pcp034_odBoxOk 6
      ⟨4851, 4915, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_37 :
    pcp034_odBoxOk 6
      ⟨4915, 4979, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_38 :
    pcp034_odBoxOk 6
      ⟨4979, 5043, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_39 :
    pcp034_odBoxOk 6
      ⟨5043, 5107, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_40 :
    pcp034_odBoxOk 6
      ⟨5107, 5171, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_41 :
    pcp034_odBoxOk 6
      ⟨5171, 5235, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_42 :
    pcp034_odBoxOk 6
      ⟨5235, 5299, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_43 :
    pcp034_odBoxOk 6
      ⟨5299, 5363, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_44 :
    pcp034_odBoxOk 6
      ⟨5363, 5427, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_45 :
    pcp034_odBoxOk 6
      ⟨5427, 5491, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_46 :
    pcp034_odBoxOk 6
      ⟨5491, 5555, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_47 :
    pcp034_odBoxOk 6
      ⟨5555, 5619, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_48 :
    pcp034_odBoxOk 6
      ⟨5619, 5683, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_49 :
    pcp034_odBoxOk 6
      ⟨5683, 5747, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_50 :
    pcp034_odBoxOk 6
      ⟨5747, 5811, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_51 :
    pcp034_odBoxOk 6
      ⟨5811, 5875, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_52 :
    pcp034_odBoxOk 6
      ⟨5875, 5939, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_53 :
    pcp034_odBoxOk 6
      ⟨5939, 6003, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_54 :
    pcp034_odBoxOk 6
      ⟨6003, 6067, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_55 :
    pcp034_odBoxOk 6
      ⟨6067, 6131, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_56 :
    pcp034_odBoxOk 6
      ⟨6131, 6195, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_57 :
    pcp034_odBoxOk 6
      ⟨6195, 6259, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_58 :
    pcp034_odBoxOk 6
      ⟨6259, 6323, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_59 :
    pcp034_odBoxOk 6
      ⟨6323, 6387, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_60 :
    pcp034_odBoxOk 6
      ⟨6387, 6451, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_61 :
    pcp034_odBoxOk 6
      ⟨6451, 6515, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_62 :
    pcp034_odBoxOk 6
      ⟨6515, 6579, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_63 :
    pcp034_odBoxOk 6
      ⟨6579, 6643, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_64 :
    pcp034_odBoxOk 6
      ⟨6643, 6707, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_65 :
    pcp034_odBoxOk 6
      ⟨6707, 6771, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_66 :
    pcp034_odBoxOk 6
      ⟨6771, 6835, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_67 :
    pcp034_odBoxOk 6
      ⟨6835, 6899, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_68 :
    pcp034_odBoxOk 6
      ⟨6899, 6963, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_69 :
    pcp034_odBoxOk 6
      ⟨6963, 7027, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_70 :
    pcp034_odBoxOk 6
      ⟨7027, 7155, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_71 :
    pcp034_odBoxOk 6
      ⟨7155, 7283, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_72 :
    pcp034_odBoxOk 6
      ⟨7283, 7411, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_73 :
    pcp034_odBoxOk 6
      ⟨7411, 7539, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_74 :
    pcp034_odBoxOk 6
      ⟨7539, 7667, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_75 :
    pcp034_odBoxOk 6
      ⟨7667, 7795, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_76 :
    pcp034_odBoxOk 6
      ⟨7795, 7923, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_77 :
    pcp034_odBoxOk 6
      ⟨7923, 8051, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_78 :
    pcp034_odBoxOk 6
      ⟨8051, 8179, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_79 :
    pcp034_odBoxOk 6
      ⟨8179, 8307, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_80 :
    pcp034_odBoxOk 6
      ⟨8307, 8435, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_81 :
    pcp034_odBoxOk 6
      ⟨8435, 8563, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_82 :
    pcp034_odBoxOk 6
      ⟨8563, 8691, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_83 :
    pcp034_odBoxOk 6
      ⟨8691, 8819, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_84 :
    pcp034_odBoxOk 6
      ⟨8819, 8947, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_85 :
    pcp034_odBoxOk 6
      ⟨8947, 9075, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_86 :
    pcp034_odBoxOk 6
      ⟨9075, 9203, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_87 :
    pcp034_odBoxOk 6
      ⟨9203, 9459, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_88 :
    pcp034_odBoxOk 6
      ⟨9459, 9715, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_89 :
    pcp034_odBoxOk 6
      ⟨9715, 9971, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_90 :
    pcp034_odBoxOk 6
      ⟨9971, 10227, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_91 :
    pcp034_odBoxOk 6
      ⟨10227, 10483, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_92 :
    pcp034_odBoxOk 6
      ⟨10483, 10739, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_93 :
    pcp034_odBoxOk 6
      ⟨10739, 10995, 512, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_94 :
    pcp034_odBoxOk 6
      ⟨10995, 11251, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_95 :
    pcp034_odBoxOk 6
      ⟨11251, 11507, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_96 :
    pcp034_odBoxOk 6
      ⟨11507, 11763, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_97 :
    pcp034_odBoxOk 6
      ⟨11763, 12019, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_98 :
    pcp034_odBoxOk 6
      ⟨12019, 12275, 512, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_99 :
    pcp034_odBoxOk 6
      ⟨12275, 12531, 512, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_100 :
    pcp034_odBoxOk 6
      ⟨12531, 12787, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_101 :
    pcp034_odBoxOk 6
      ⟨12787, 13043, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_102 :
    pcp034_odBoxOk 6
      ⟨13043, 13555, 512, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_103 :
    pcp034_odBoxOk 6
      ⟨13555, 14067, 512, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_104 :
    pcp034_odBoxOk 6
      ⟨14067, 14579, 512, 21, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_105 :
    pcp034_odBoxOk 6
      ⟨14579, 15091, 512, 20, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_106 :
    pcp034_odBoxOk 6
      ⟨15091, 15603, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_107 :
    pcp034_odBoxOk 6
      ⟨15603, 16115, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_108 :
    pcp034_odBoxOk 6
      ⟨16115, 16627, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_109 :
    pcp034_odBoxOk 6
      ⟨16627, 17139, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_110 :
    pcp034_odBoxOk 6
      ⟨17139, 17651, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_111 :
    pcp034_odBoxOk 6
      ⟨17651, 18163, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_112 :
    pcp034_odBoxOk 6
      ⟨18163, 18675, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_113 :
    pcp034_odBoxOk 6
      ⟨18675, 19187, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_114 :
    pcp034_odBoxOk 6
      ⟨19187, 19699, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_115 :
    pcp034_odBoxOk 6
      ⟨19699, 20211, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_116 :
    pcp034_odBoxOk 6
      ⟨20211, 21235, 512, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_117 :
    pcp034_odBoxOk 6
      ⟨21235, 22259, 512, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_118 :
    pcp034_odBoxOk 6
      ⟨22259, 23283, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_119 :
    pcp034_odBoxOk 6
      ⟨46566, 47859, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp034_od6_s1_120 :
    pcp034_odBoxOk 6
      ⟨47859, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp034_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3965, 3967, 512, 47, 12, 1, false⟩, ⟨3967, 3971, 512, 41, 12, 1, false⟩,
   ⟨3971, 3979, 512, 41, 12, 1, false⟩, ⟨3979, 3987, 512, 41, 11, 1, false⟩,
   ⟨3987, 3995, 512, 41, 11, 1, false⟩, ⟨3995, 4003, 512, 41, 11, 1, false⟩,
   ⟨4003, 4019, 512, 41, 13, 1, false⟩, ⟨4019, 4035, 512, 41, 11, 1, false⟩,
   ⟨4035, 4051, 512, 41, 10, 1, false⟩, ⟨4051, 4067, 512, 41, 10, 1, false⟩,
   ⟨4067, 4083, 512, 41, 9, 1, false⟩, ⟨4083, 4099, 512, 41, 9, 1, false⟩,
   ⟨4099, 4115, 512, 40, 9, 1, false⟩, ⟨4115, 4131, 512, 40, 9, 1, false⟩,
   ⟨4131, 4147, 512, 40, 9, 1, false⟩, ⟨4147, 4179, 512, 40, 13, 2, false⟩,
   ⟨4179, 4211, 512, 40, 10, 1, false⟩, ⟨4211, 4243, 512, 40, 9, 1, false⟩,
   ⟨4243, 4275, 512, 40, 9, 1, false⟩, ⟨4275, 4307, 512, 40, 9, 1, false⟩,
   ⟨4307, 4339, 512, 40, 9, 1, false⟩, ⟨4339, 4371, 512, 40, 8, 1, false⟩,
   ⟨4371, 4403, 512, 40, 8, 1, false⟩, ⟨4403, 4435, 512, 40, 7, 1, false⟩,
   ⟨4435, 4467, 512, 40, 7, 1, false⟩, ⟨4467, 4499, 512, 40, 7, 1, false⟩,
   ⟨4499, 4531, 512, 40, 7, 1, false⟩, ⟨4531, 4563, 512, 40, 7, 1, false⟩,
   ⟨4563, 4595, 512, 40, 7, 1, false⟩, ⟨4595, 4627, 512, 40, 7, 1, false⟩,
   ⟨4627, 4659, 512, 39, 7, 1, false⟩, ⟨4659, 4691, 512, 39, 7, 1, false⟩,
   ⟨4691, 4723, 512, 39, 7, 1, false⟩, ⟨4723, 4755, 512, 39, 7, 1, false⟩,
   ⟨4755, 4787, 512, 39, 7, 1, false⟩, ⟨4787, 4851, 512, 39, 11, 1, false⟩,
   ⟨4851, 4915, 512, 39, 9, 1, false⟩, ⟨4915, 4979, 512, 39, 9, 1, false⟩,
   ⟨4979, 5043, 512, 39, 8, 1, false⟩, ⟨5043, 5107, 512, 39, 8, 1, false⟩,
   ⟨5107, 5171, 512, 39, 7, 1, false⟩, ⟨5171, 5235, 512, 38, 7, 1, false⟩,
   ⟨5235, 5299, 512, 38, 7, 1, false⟩, ⟨5299, 5363, 512, 38, 7, 1, false⟩,
   ⟨5363, 5427, 512, 38, 7, 1, false⟩, ⟨5427, 5491, 512, 38, 7, 1, false⟩,
   ⟨5491, 5555, 512, 38, 7, 1, false⟩, ⟨5555, 5619, 512, 38, 7, 1, false⟩,
   ⟨5619, 5683, 512, 38, 7, 1, false⟩, ⟨5683, 5747, 512, 37, 7, 1, false⟩,
   ⟨5747, 5811, 512, 37, 7, 1, false⟩, ⟨5811, 5875, 512, 37, 7, 1, false⟩,
   ⟨5875, 5939, 512, 37, 7, 1, false⟩, ⟨5939, 6003, 512, 37, 7, 1, false⟩,
   ⟨6003, 6067, 512, 37, 7, 1, false⟩, ⟨6067, 6131, 512, 37, 7, 1, false⟩,
   ⟨6131, 6195, 512, 37, 7, 1, false⟩, ⟨6195, 6259, 512, 36, 6, 1, false⟩,
   ⟨6259, 6323, 512, 36, 6, 1, false⟩, ⟨6323, 6387, 512, 36, 6, 1, false⟩]
def pcp034_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6387, 6451, 512, 36, 6, 1, false⟩, ⟨6451, 6515, 512, 36, 6, 1, false⟩,
   ⟨6515, 6579, 512, 36, 5, 1, false⟩, ⟨6579, 6643, 512, 36, 5, 1, false⟩,
   ⟨6643, 6707, 512, 36, 5, 1, false⟩, ⟨6707, 6771, 512, 35, 5, 1, false⟩,
   ⟨6771, 6835, 512, 35, 5, 1, false⟩, ⟨6835, 6899, 512, 35, 5, 1, false⟩,
   ⟨6899, 6963, 512, 35, 5, 1, false⟩, ⟨6963, 7027, 512, 35, 5, 1, false⟩,
   ⟨7027, 7155, 512, 35, 8, 1, false⟩, ⟨7155, 7283, 512, 35, 7, 1, false⟩,
   ⟨7283, 7411, 512, 34, 7, 1, false⟩, ⟨7411, 7539, 512, 34, 7, 1, false⟩,
   ⟨7539, 7667, 512, 34, 6, 1, false⟩, ⟨7667, 7795, 512, 34, 5, 1, false⟩,
   ⟨7795, 7923, 512, 33, 5, 1, false⟩, ⟨7923, 8051, 512, 33, 5, 1, false⟩,
   ⟨8051, 8179, 512, 33, 5, 1, false⟩, ⟨8179, 8307, 512, 33, 5, 1, false⟩,
   ⟨8307, 8435, 512, 32, 5, 1, false⟩, ⟨8435, 8563, 512, 32, 5, 1, false⟩,
   ⟨8563, 8691, 512, 32, 5, 1, false⟩, ⟨8691, 8819, 512, 32, 5, 1, false⟩,
   ⟨8819, 8947, 512, 31, 5, 1, false⟩, ⟨8947, 9075, 512, 31, 5, 1, false⟩,
   ⟨9075, 9203, 512, 31, 5, 1, false⟩, ⟨9203, 9459, 512, 31, 7, 1, false⟩,
   ⟨9459, 9715, 512, 30, 6, 1, false⟩, ⟨9715, 9971, 512, 30, 5, 1, false⟩,
   ⟨9971, 10227, 512, 29, 5, 1, false⟩, ⟨10227, 10483, 512, 29, 5, 1, false⟩,
   ⟨10483, 10739, 512, 28, 5, 1, false⟩, ⟨10739, 10995, 512, 28, 5, 1, false⟩,
   ⟨10995, 11251, 512, 27, 5, 1, false⟩, ⟨11251, 11507, 512, 27, 5, 1, false⟩,
   ⟨11507, 11763, 512, 26, 5, 1, false⟩, ⟨11763, 12019, 512, 26, 5, 1, false⟩,
   ⟨12019, 12275, 512, 25, 4, 1, false⟩, ⟨12275, 12531, 512, 25, 4, 1, false⟩,
   ⟨12531, 12787, 512, 24, 6, 0, false⟩, ⟨12787, 13043, 512, 24, 5, 0, false⟩,
   ⟨13043, 13555, 512, 23, 6, 1, false⟩, ⟨13555, 14067, 512, 22, 5, 1, false⟩,
   ⟨14067, 14579, 512, 21, 5, 1, false⟩, ⟨14579, 15091, 512, 20, 7, 0, false⟩,
   ⟨15091, 15603, 512, 19, 5, 0, false⟩, ⟨15603, 16115, 512, 18, 5, 0, false⟩,
   ⟨16115, 16627, 512, 17, 5, 0, false⟩, ⟨16627, 17139, 512, 16, 5, 0, false⟩,
   ⟨17139, 17651, 512, 15, 5, 0, false⟩, ⟨17651, 18163, 512, 14, 5, 0, false⟩,
   ⟨18163, 18675, 512, 13, 4, 0, false⟩, ⟨18675, 19187, 512, 12, 4, 0, false⟩,
   ⟨19187, 19699, 512, 11, 4, 0, false⟩, ⟨19699, 20211, 512, 10, 4, 0, false⟩,
   ⟨20211, 21235, 512, 9, 7, 1, false⟩, ⟨21235, 22259, 512, 7, 6, 0, false⟩,
   ⟨22259, 23283, 512, 5, 5, 0, false⟩, ⟨46566, 47859, 1024, 3, 3, 0, false⟩]
def pcp034_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨47859, 49152, 1024, 2, 2, 0, false⟩]
def pcp034_od6_s1_boxes : List OddFastBox :=
  pcp034_od6_s1_boxes_c0 ++ pcp034_od6_s1_boxes_c1 ++ pcp034_od6_s1_boxes_c2
private theorem pcp034_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 6 48 1 49152 1024
      6387 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 6 48 1 49152 1024
      3965 512 (pcp034_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_59 <|
  hr
private theorem pcp034_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 6 48 1 49152 1024
      47859 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 6 48 1 49152 1024
      6387 512 (pcp034_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_119 <|
  hr
private theorem pcp034_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 6 48 1 49152 1024
      47859 1024 pcp034_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp034_od6_s1_120 <|
  checkOddSegFast_nil (by decide)
theorem pcp034_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp034_pPos pcp034_pNeg pcp034_pPosCol pcp034_pNegCol
      515 517 1320 1330 1000 6 48 1 49152 1024
      3965 512 pcp034_od6_s1_boxes = true :=
  pcp034_od6_s1_ok_s0 <|
  pcp034_od6_s1_ok_s1 <|
  pcp034_od6_s1_ok_last

theorem pcp034_od6_s1 :
    OnRect 515 517 1320 1330 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp034_alpha 48 1 6
        3965 512 49152 1024) :=
  pcp034_oddSeg 6 3965 512 (by decide) 49152 1024 (by decide)
    pcp034_od6_s1_boxes rfl pcp034_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
