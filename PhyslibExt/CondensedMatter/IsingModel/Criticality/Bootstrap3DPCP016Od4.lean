/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP016Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[7/5,701/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp016_od4_s0_0 :
    pcp016_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_1 :
    pcp016_odBoxOk 4
      ⟨41, 42, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_2 :
    pcp016_odBoxOk 4
      ⟨42, 43, 8, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_3 :
    pcp016_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_4 :
    pcp016_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_5 :
    pcp016_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_6 :
    pcp016_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_7 :
    pcp016_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_8 :
    pcp016_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_9 :
    pcp016_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_10 :
    pcp016_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_11 :
    pcp016_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_12 :
    pcp016_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_13 :
    pcp016_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_14 :
    pcp016_odBoxOk 4
      ⟨188, 189, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_15 :
    pcp016_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_16 :
    pcp016_odBoxOk 4
      ⟨190, 191, 32, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_17 :
    pcp016_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_18 :
    pcp016_odBoxOk 4
      ⟨383, 384, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_19 :
    pcp016_odBoxOk 4
      ⟨384, 385, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_20 :
    pcp016_odBoxOk 4
      ⟨385, 386, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_21 :
    pcp016_odBoxOk 4
      ⟨772, 773, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_22 :
    pcp016_odBoxOk 4
      ⟨773, 774, 128, 42, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_23 :
    pcp016_odBoxOk 4
      ⟨3096, 3097, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s0_24 :
    pcp016_odBoxOk 4
      ⟨6194, 6195, 1024, 48, 18, 1, false⟩ = true := by
  decide +kernel
def pcp016_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 11, 1, true⟩, ⟨41, 42, 8, 43, 11, 1, true⟩, ⟨42, 43, 8, 43, 13, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 12, 1, false⟩,
   ⟨89, 90, 16, 43, 12, 1, false⟩, ⟨90, 91, 16, 43, 13, 1, false⟩,
   ⟨182, 183, 32, 43, 10, 1, false⟩, ⟨183, 184, 32, 43, 10, 1, false⟩,
   ⟨184, 185, 32, 43, 10, 1, false⟩, ⟨185, 186, 32, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 11, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨188, 189, 32, 43, 12, 1, false⟩, ⟨189, 190, 32, 43, 12, 1, false⟩,
   ⟨190, 191, 32, 43, 15, 1, false⟩, ⟨382, 383, 64, 43, 12, 1, false⟩,
   ⟨383, 384, 64, 43, 12, 1, false⟩, ⟨384, 385, 64, 42, 13, 1, false⟩,
   ⟨385, 386, 64, 42, 15, 1, false⟩, ⟨772, 773, 128, 42, 14, 1, false⟩,
   ⟨773, 774, 128, 42, 16, 1, false⟩, ⟨3096, 3097, 512, 48, 15, 1, false⟩,
   ⟨6194, 6195, 1024, 48, 18, 1, false⟩]
theorem pcp016_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 4 48 1 6195 1024 40 8 pcp016_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od4_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 4
        40 8 6195 1024) :=
  pcp016_oddSeg 4 40 8 (by decide) 6195 1024 (by decide)
    pcp016_od4_s0_boxes rfl pcp016_od4_s0_ok

theorem pcp016_od4_s1_0 :
    pcp016_odBoxOk 4
      ⟨6291, 6293, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_1 :
    pcp016_odBoxOk 4
      ⟨6293, 6297, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_2 :
    pcp016_odBoxOk 4
      ⟨6297, 6305, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_3 :
    pcp016_odBoxOk 4
      ⟨6305, 6321, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_4 :
    pcp016_odBoxOk 4
      ⟨6321, 6337, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_5 :
    pcp016_odBoxOk 4
      ⟨6337, 6353, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_6 :
    pcp016_odBoxOk 4
      ⟨6353, 6369, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_7 :
    pcp016_odBoxOk 4
      ⟨6369, 6401, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_8 :
    pcp016_odBoxOk 4
      ⟨6401, 6433, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_9 :
    pcp016_odBoxOk 4
      ⟨6433, 6465, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_10 :
    pcp016_odBoxOk 4
      ⟨6465, 6497, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_11 :
    pcp016_odBoxOk 4
      ⟨6497, 6529, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_12 :
    pcp016_odBoxOk 4
      ⟨6529, 6561, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_13 :
    pcp016_odBoxOk 4
      ⟨6561, 6593, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_14 :
    pcp016_odBoxOk 4
      ⟨6593, 6625, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_15 :
    pcp016_odBoxOk 4
      ⟨6625, 6689, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_16 :
    pcp016_odBoxOk 4
      ⟨6689, 6753, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_17 :
    pcp016_odBoxOk 4
      ⟨6753, 6817, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_18 :
    pcp016_odBoxOk 4
      ⟨6817, 6881, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_19 :
    pcp016_odBoxOk 4
      ⟨6881, 6945, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_20 :
    pcp016_odBoxOk 4
      ⟨6945, 7009, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_21 :
    pcp016_odBoxOk 4
      ⟨7009, 7073, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_22 :
    pcp016_odBoxOk 4
      ⟨7073, 7137, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_23 :
    pcp016_odBoxOk 4
      ⟨7137, 7201, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_24 :
    pcp016_odBoxOk 4
      ⟨7201, 7265, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_25 :
    pcp016_odBoxOk 4
      ⟨7265, 7329, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_26 :
    pcp016_odBoxOk 4
      ⟨7329, 7393, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_27 :
    pcp016_odBoxOk 4
      ⟨7393, 7457, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_28 :
    pcp016_odBoxOk 4
      ⟨7457, 7521, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_29 :
    pcp016_odBoxOk 4
      ⟨7521, 7585, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_30 :
    pcp016_odBoxOk 4
      ⟨7585, 7649, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_31 :
    pcp016_odBoxOk 4
      ⟨7649, 7713, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_32 :
    pcp016_odBoxOk 4
      ⟨7713, 7777, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_33 :
    pcp016_odBoxOk 4
      ⟨7777, 7841, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_34 :
    pcp016_odBoxOk 4
      ⟨7841, 7905, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_35 :
    pcp016_odBoxOk 4
      ⟨7905, 7969, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_36 :
    pcp016_odBoxOk 4
      ⟨7969, 8033, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_37 :
    pcp016_odBoxOk 4
      ⟨8033, 8097, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_38 :
    pcp016_odBoxOk 4
      ⟨8097, 8161, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_39 :
    pcp016_odBoxOk 4
      ⟨8161, 8225, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_40 :
    pcp016_odBoxOk 4
      ⟨8225, 8289, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_41 :
    pcp016_odBoxOk 4
      ⟨8289, 8353, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_42 :
    pcp016_odBoxOk 4
      ⟨8353, 8417, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_43 :
    pcp016_odBoxOk 4
      ⟨8417, 8481, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_44 :
    pcp016_odBoxOk 4
      ⟨8481, 8545, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_45 :
    pcp016_odBoxOk 4
      ⟨8545, 8609, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_46 :
    pcp016_odBoxOk 4
      ⟨8609, 8673, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_47 :
    pcp016_odBoxOk 4
      ⟨8673, 8737, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_48 :
    pcp016_odBoxOk 4
      ⟨8737, 8801, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_49 :
    pcp016_odBoxOk 4
      ⟨8801, 8865, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_50 :
    pcp016_odBoxOk 4
      ⟨8865, 8929, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_51 :
    pcp016_odBoxOk 4
      ⟨8929, 8993, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_52 :
    pcp016_odBoxOk 4
      ⟨8993, 9057, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_53 :
    pcp016_odBoxOk 4
      ⟨9057, 9121, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_54 :
    pcp016_odBoxOk 4
      ⟨9121, 9185, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_55 :
    pcp016_odBoxOk 4
      ⟨9185, 9249, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_56 :
    pcp016_odBoxOk 4
      ⟨9249, 9313, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_57 :
    pcp016_odBoxOk 4
      ⟨9313, 9377, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_58 :
    pcp016_odBoxOk 4
      ⟨9377, 9441, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_59 :
    pcp016_odBoxOk 4
      ⟨9441, 9505, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_60 :
    pcp016_odBoxOk 4
      ⟨9505, 9569, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_61 :
    pcp016_odBoxOk 4
      ⟨9569, 9633, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_62 :
    pcp016_odBoxOk 4
      ⟨9633, 9665, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_63 :
    pcp016_odBoxOk 4
      ⟨9665, 9697, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_64 :
    pcp016_odBoxOk 4
      ⟨9697, 9729, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_65 :
    pcp016_odBoxOk 4
      ⟨9729, 9761, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_66 :
    pcp016_odBoxOk 4
      ⟨9761, 9793, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_67 :
    pcp016_odBoxOk 4
      ⟨9793, 9825, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_68 :
    pcp016_odBoxOk 4
      ⟨9825, 9857, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_69 :
    pcp016_odBoxOk 4
      ⟨9857, 9889, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_70 :
    pcp016_odBoxOk 4
      ⟨9889, 9921, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_71 :
    pcp016_odBoxOk 4
      ⟨9921, 9953, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_72 :
    pcp016_odBoxOk 4
      ⟨9953, 9985, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_73 :
    pcp016_odBoxOk 4
      ⟨9985, 10017, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_74 :
    pcp016_odBoxOk 4
      ⟨10017, 10049, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_75 :
    pcp016_odBoxOk 4
      ⟨10049, 10081, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_76 :
    pcp016_odBoxOk 4
      ⟨10081, 10113, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_77 :
    pcp016_odBoxOk 4
      ⟨10113, 10177, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_78 :
    pcp016_odBoxOk 4
      ⟨10177, 10241, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_79 :
    pcp016_odBoxOk 4
      ⟨10241, 10305, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_80 :
    pcp016_odBoxOk 4
      ⟨10305, 10369, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_81 :
    pcp016_odBoxOk 4
      ⟨10369, 10433, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_82 :
    pcp016_odBoxOk 4
      ⟨10433, 10497, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_83 :
    pcp016_odBoxOk 4
      ⟨10497, 10561, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_84 :
    pcp016_odBoxOk 4
      ⟨10561, 10625, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_85 :
    pcp016_odBoxOk 4
      ⟨10625, 10689, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_86 :
    pcp016_odBoxOk 4
      ⟨10689, 10753, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_87 :
    pcp016_odBoxOk 4
      ⟨10753, 10817, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_88 :
    pcp016_odBoxOk 4
      ⟨10817, 10881, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_89 :
    pcp016_odBoxOk 4
      ⟨10881, 10945, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_90 :
    pcp016_odBoxOk 4
      ⟨10945, 11073, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_91 :
    pcp016_odBoxOk 4
      ⟨11073, 11201, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_92 :
    pcp016_odBoxOk 4
      ⟨11201, 11329, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_93 :
    pcp016_odBoxOk 4
      ⟨11329, 11457, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_94 :
    pcp016_odBoxOk 4
      ⟨11457, 11585, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_95 :
    pcp016_odBoxOk 4
      ⟨11585, 11713, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_96 :
    pcp016_odBoxOk 4
      ⟨11713, 11841, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_97 :
    pcp016_odBoxOk 4
      ⟨11841, 11969, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_98 :
    pcp016_odBoxOk 4
      ⟨11969, 12097, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_99 :
    pcp016_odBoxOk 4
      ⟨12097, 12225, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_100 :
    pcp016_odBoxOk 4
      ⟨12225, 12353, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_101 :
    pcp016_odBoxOk 4
      ⟨12353, 12481, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_102 :
    pcp016_odBoxOk 4
      ⟨12481, 12609, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_103 :
    pcp016_odBoxOk 4
      ⟨12609, 12865, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_104 :
    pcp016_odBoxOk 4
      ⟨12865, 13121, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_105 :
    pcp016_odBoxOk 4
      ⟨13121, 13377, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_106 :
    pcp016_odBoxOk 4
      ⟨13377, 13633, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_107 :
    pcp016_odBoxOk 4
      ⟨13633, 13889, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_108 :
    pcp016_odBoxOk 4
      ⟨13889, 14145, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_109 :
    pcp016_odBoxOk 4
      ⟨14145, 14401, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_110 :
    pcp016_odBoxOk 4
      ⟨14401, 14657, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_111 :
    pcp016_odBoxOk 4
      ⟨14657, 14913, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_112 :
    pcp016_odBoxOk 4
      ⟨14913, 15169, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_113 :
    pcp016_odBoxOk 4
      ⟨15169, 15425, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_114 :
    pcp016_odBoxOk 4
      ⟨15425, 15681, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_115 :
    pcp016_odBoxOk 4
      ⟨15681, 15937, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_116 :
    pcp016_odBoxOk 4
      ⟨15937, 16193, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_117 :
    pcp016_odBoxOk 4
      ⟨16193, 16705, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_118 :
    pcp016_odBoxOk 4
      ⟨16705, 17217, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_119 :
    pcp016_odBoxOk 4
      ⟨17217, 17729, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_120 :
    pcp016_odBoxOk 4
      ⟨17729, 18241, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_121 :
    pcp016_odBoxOk 4
      ⟨18241, 18753, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_122 :
    pcp016_odBoxOk 4
      ⟨18753, 19265, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_123 :
    pcp016_odBoxOk 4
      ⟨19265, 19777, 1024, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_124 :
    pcp016_odBoxOk 4
      ⟨19777, 20289, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_125 :
    pcp016_odBoxOk 4
      ⟨20289, 20801, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_126 :
    pcp016_odBoxOk 4
      ⟨20801, 21313, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_127 :
    pcp016_odBoxOk 4
      ⟨21313, 21825, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_128 :
    pcp016_odBoxOk 4
      ⟨21825, 22337, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_129 :
    pcp016_odBoxOk 4
      ⟨22337, 22849, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_130 :
    pcp016_odBoxOk 4
      ⟨22849, 23361, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_131 :
    pcp016_odBoxOk 4
      ⟨23361, 24385, 1024, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_132 :
    pcp016_odBoxOk 4
      ⟨24385, 25409, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_133 :
    pcp016_odBoxOk 4
      ⟨25409, 26433, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_134 :
    pcp016_odBoxOk 4
      ⟨26433, 27457, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_135 :
    pcp016_odBoxOk 4
      ⟨27457, 28481, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_136 :
    pcp016_odBoxOk 4
      ⟨28481, 29505, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_137 :
    pcp016_odBoxOk 4
      ⟨29505, 30529, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_138 :
    pcp016_odBoxOk 4
      ⟨30529, 31553, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_139 :
    pcp016_odBoxOk 4
      ⟨31553, 32577, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_140 :
    pcp016_odBoxOk 4
      ⟨32577, 33601, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_141 :
    pcp016_odBoxOk 4
      ⟨33601, 34625, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_142 :
    pcp016_odBoxOk 4
      ⟨34625, 35649, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_143 :
    pcp016_odBoxOk 4
      ⟨35649, 36673, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_144 :
    pcp016_odBoxOk 4
      ⟨36673, 37697, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_145 :
    pcp016_odBoxOk 4
      ⟨37697, 38721, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_146 :
    pcp016_odBoxOk 4
      ⟨38721, 40769, 1024, 11, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_147 :
    pcp016_odBoxOk 4
      ⟨40769, 42817, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_148 :
    pcp016_odBoxOk 4
      ⟨42817, 44865, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_149 :
    pcp016_odBoxOk 4
      ⟨44865, 46913, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od4_s1_150 :
    pcp016_odBoxOk 4
      ⟨46913, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp016_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6291, 6293, 1024, 48, 13, 1, false⟩, ⟨6293, 6297, 1024, 48, 13, 1, false⟩,
   ⟨6297, 6305, 1024, 42, 13, 1, false⟩, ⟨6305, 6321, 1024, 42, 14, 1, false⟩,
   ⟨6321, 6337, 1024, 42, 13, 1, false⟩, ⟨6337, 6353, 1024, 42, 12, 1, false⟩,
   ⟨6353, 6369, 1024, 42, 12, 1, false⟩, ⟨6369, 6401, 1024, 42, 14, 1, false⟩,
   ⟨6401, 6433, 1024, 42, 12, 1, false⟩, ⟨6433, 6465, 1024, 42, 11, 1, false⟩,
   ⟨6465, 6497, 1024, 42, 11, 1, false⟩, ⟨6497, 6529, 1024, 42, 11, 1, false⟩,
   ⟨6529, 6561, 1024, 42, 10, 1, false⟩, ⟨6561, 6593, 1024, 42, 10, 1, false⟩,
   ⟨6593, 6625, 1024, 42, 10, 1, false⟩, ⟨6625, 6689, 1024, 42, 12, 1, false⟩,
   ⟨6689, 6753, 1024, 42, 11, 1, false⟩, ⟨6753, 6817, 1024, 42, 10, 1, false⟩,
   ⟨6817, 6881, 1024, 42, 10, 1, false⟩, ⟨6881, 6945, 1024, 42, 10, 1, false⟩,
   ⟨6945, 7009, 1024, 42, 9, 1, false⟩, ⟨7009, 7073, 1024, 42, 9, 1, false⟩,
   ⟨7073, 7137, 1024, 42, 9, 1, false⟩, ⟨7137, 7201, 1024, 42, 9, 1, false⟩,
   ⟨7201, 7265, 1024, 41, 9, 1, false⟩, ⟨7265, 7329, 1024, 41, 9, 1, false⟩,
   ⟨7329, 7393, 1024, 41, 8, 1, false⟩, ⟨7393, 7457, 1024, 41, 8, 1, false⟩,
   ⟨7457, 7521, 1024, 41, 8, 1, false⟩, ⟨7521, 7585, 1024, 41, 8, 1, false⟩,
   ⟨7585, 7649, 1024, 41, 8, 1, false⟩, ⟨7649, 7713, 1024, 41, 8, 1, false⟩,
   ⟨7713, 7777, 1024, 41, 8, 1, false⟩, ⟨7777, 7841, 1024, 41, 8, 1, false⟩,
   ⟨7841, 7905, 1024, 41, 8, 1, false⟩, ⟨7905, 7969, 1024, 41, 8, 1, false⟩,
   ⟨7969, 8033, 1024, 41, 8, 1, false⟩, ⟨8033, 8097, 1024, 41, 8, 1, false⟩,
   ⟨8097, 8161, 1024, 41, 8, 1, false⟩, ⟨8161, 8225, 1024, 41, 8, 1, false⟩,
   ⟨8225, 8289, 1024, 40, 8, 1, false⟩, ⟨8289, 8353, 1024, 40, 8, 1, false⟩,
   ⟨8353, 8417, 1024, 40, 8, 1, false⟩, ⟨8417, 8481, 1024, 40, 8, 1, false⟩,
   ⟨8481, 8545, 1024, 40, 8, 1, false⟩, ⟨8545, 8609, 1024, 40, 8, 1, false⟩,
   ⟨8609, 8673, 1024, 40, 8, 1, false⟩, ⟨8673, 8737, 1024, 40, 8, 1, false⟩,
   ⟨8737, 8801, 1024, 40, 8, 1, false⟩, ⟨8801, 8865, 1024, 40, 8, 1, false⟩,
   ⟨8865, 8929, 1024, 40, 8, 1, false⟩, ⟨8929, 8993, 1024, 40, 8, 1, false⟩,
   ⟨8993, 9057, 1024, 40, 8, 1, false⟩, ⟨9057, 9121, 1024, 40, 9, 1, false⟩,
   ⟨9121, 9185, 1024, 40, 9, 1, false⟩, ⟨9185, 9249, 1024, 40, 9, 1, false⟩,
   ⟨9249, 9313, 1024, 39, 9, 1, false⟩, ⟨9313, 9377, 1024, 39, 9, 1, false⟩,
   ⟨9377, 9441, 1024, 39, 9, 1, false⟩, ⟨9441, 9505, 1024, 39, 9, 1, false⟩]
def pcp016_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨9505, 9569, 1024, 39, 10, 1, false⟩, ⟨9569, 9633, 1024, 39, 11, 1, false⟩,
   ⟨9633, 9665, 1024, 39, 9, 1, false⟩, ⟨9665, 9697, 1024, 39, 9, 1, false⟩,
   ⟨9697, 9729, 1024, 39, 9, 1, false⟩, ⟨9729, 9761, 1024, 39, 9, 1, false⟩,
   ⟨9761, 9793, 1024, 39, 9, 1, false⟩, ⟨9793, 9825, 1024, 39, 9, 1, false⟩,
   ⟨9825, 9857, 1024, 39, 9, 1, false⟩, ⟨9857, 9889, 1024, 39, 9, 1, false⟩,
   ⟨9889, 9921, 1024, 39, 9, 1, false⟩, ⟨9921, 9953, 1024, 39, 9, 1, false⟩,
   ⟨9953, 9985, 1024, 39, 9, 1, false⟩, ⟨9985, 10017, 1024, 39, 9, 1, false⟩,
   ⟨10017, 10049, 1024, 39, 9, 1, false⟩, ⟨10049, 10081, 1024, 39, 9, 1, false⟩,
   ⟨10081, 10113, 1024, 39, 9, 1, false⟩, ⟨10113, 10177, 1024, 39, 11, 1, false⟩,
   ⟨10177, 10241, 1024, 39, 10, 1, false⟩, ⟨10241, 10305, 1024, 38, 9, 1, false⟩,
   ⟨10305, 10369, 1024, 38, 9, 1, false⟩, ⟨10369, 10433, 1024, 38, 9, 1, false⟩,
   ⟨10433, 10497, 1024, 38, 8, 1, false⟩, ⟨10497, 10561, 1024, 38, 8, 1, false⟩,
   ⟨10561, 10625, 1024, 38, 8, 1, false⟩, ⟨10625, 10689, 1024, 38, 7, 1, false⟩,
   ⟨10689, 10753, 1024, 38, 7, 1, false⟩, ⟨10753, 10817, 1024, 38, 7, 1, false⟩,
   ⟨10817, 10881, 1024, 38, 7, 1, false⟩, ⟨10881, 10945, 1024, 38, 7, 1, false⟩,
   ⟨10945, 11073, 1024, 38, 10, 1, false⟩, ⟨11073, 11201, 1024, 38, 8, 1, false⟩,
   ⟨11201, 11329, 1024, 38, 8, 1, false⟩, ⟨11329, 11457, 1024, 37, 7, 1, false⟩,
   ⟨11457, 11585, 1024, 37, 7, 1, false⟩, ⟨11585, 11713, 1024, 37, 7, 1, false⟩,
   ⟨11713, 11841, 1024, 37, 7, 1, false⟩, ⟨11841, 11969, 1024, 37, 7, 1, false⟩,
   ⟨11969, 12097, 1024, 37, 6, 1, false⟩, ⟨12097, 12225, 1024, 37, 6, 1, false⟩,
   ⟨12225, 12353, 1024, 37, 6, 1, false⟩, ⟨12353, 12481, 1024, 36, 6, 1, false⟩,
   ⟨12481, 12609, 1024, 36, 5, 1, false⟩, ⟨12609, 12865, 1024, 36, 8, 1, false⟩,
   ⟨12865, 13121, 1024, 36, 7, 1, false⟩, ⟨13121, 13377, 1024, 36, 7, 1, false⟩,
   ⟨13377, 13633, 1024, 35, 6, 1, false⟩, ⟨13633, 13889, 1024, 35, 6, 1, false⟩,
   ⟨13889, 14145, 1024, 35, 6, 1, false⟩, ⟨14145, 14401, 1024, 35, 5, 1, false⟩,
   ⟨14401, 14657, 1024, 34, 5, 1, false⟩, ⟨14657, 14913, 1024, 34, 5, 1, false⟩,
   ⟨14913, 15169, 1024, 34, 5, 1, false⟩, ⟨15169, 15425, 1024, 34, 5, 1, false⟩,
   ⟨15425, 15681, 1024, 33, 5, 1, false⟩, ⟨15681, 15937, 1024, 33, 5, 1, false⟩,
   ⟨15937, 16193, 1024, 33, 5, 1, false⟩, ⟨16193, 16705, 1024, 33, 7, 1, false⟩,
   ⟨16705, 17217, 1024, 32, 6, 1, false⟩, ⟨17217, 17729, 1024, 32, 6, 1, false⟩]
def pcp016_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨17729, 18241, 1024, 31, 5, 1, false⟩, ⟨18241, 18753, 1024, 31, 5, 1, false⟩,
   ⟨18753, 19265, 1024, 30, 7, 0, false⟩, ⟨19265, 19777, 1024, 30, 6, 0, false⟩,
   ⟨19777, 20289, 1024, 29, 5, 0, false⟩, ⟨20289, 20801, 1024, 29, 5, 0, false⟩,
   ⟨20801, 21313, 1024, 28, 5, 0, false⟩, ⟨21313, 21825, 1024, 28, 5, 0, false⟩,
   ⟨21825, 22337, 1024, 27, 5, 0, false⟩, ⟨22337, 22849, 1024, 27, 5, 0, false⟩,
   ⟨22849, 23361, 1024, 26, 5, 0, false⟩, ⟨23361, 24385, 1024, 26, 8, 1, false⟩,
   ⟨24385, 25409, 1024, 25, 6, 1, false⟩, ⟨25409, 26433, 1024, 24, 6, 0, false⟩,
   ⟨26433, 27457, 1024, 23, 6, 0, false⟩, ⟨27457, 28481, 1024, 22, 5, 0, false⟩,
   ⟨28481, 29505, 1024, 21, 5, 0, false⟩, ⟨29505, 30529, 1024, 20, 5, 0, false⟩,
   ⟨30529, 31553, 1024, 19, 5, 0, false⟩, ⟨31553, 32577, 1024, 18, 5, 0, false⟩,
   ⟨32577, 33601, 1024, 17, 5, 0, false⟩, ⟨33601, 34625, 1024, 16, 5, 0, false⟩,
   ⟨34625, 35649, 1024, 15, 5, 0, false⟩, ⟨35649, 36673, 1024, 14, 4, 0, false⟩,
   ⟨36673, 37697, 1024, 13, 4, 0, false⟩, ⟨37697, 38721, 1024, 12, 4, 0, false⟩,
   ⟨38721, 40769, 1024, 11, 7, 1, false⟩, ⟨40769, 42817, 1024, 9, 6, 0, false⟩,
   ⟨42817, 44865, 1024, 7, 5, 0, false⟩, ⟨44865, 46913, 1024, 5, 5, 0, false⟩,
   ⟨46913, 49152, 1024, 3, 3, 0, false⟩]
def pcp016_od4_s1_boxes : List OddFastBox :=
  pcp016_od4_s1_boxes_c0 ++ pcp016_od4_s1_boxes_c1 ++ pcp016_od4_s1_boxes_c2
private theorem pcp016_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 4 48 1 49152 1024
      9505 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 4 48 1 49152 1024
      6291 1024 (pcp016_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_59 <|
  hr
private theorem pcp016_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 4 48 1 49152 1024
      17729 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 4 48 1 49152 1024
      9505 1024 (pcp016_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_119 <|
  hr
private theorem pcp016_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 4 48 1 49152 1024
      17729 1024 pcp016_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od4_s1_150 <|
  checkOddSegFast_nil (by decide)
theorem pcp016_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 4 48 1 49152 1024
      6291 1024 pcp016_od4_s1_boxes = true :=
  pcp016_od4_s1_ok_s0 <|
  pcp016_od4_s1_ok_s1 <|
  pcp016_od4_s1_ok_last

theorem pcp016_od4_s1 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 4
        6291 1024 49152 1024) :=
  pcp016_oddSeg 4 6291 1024 (by decide) 49152 1024 (by decide)
    pcp016_od4_s1_boxes rfl pcp016_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
