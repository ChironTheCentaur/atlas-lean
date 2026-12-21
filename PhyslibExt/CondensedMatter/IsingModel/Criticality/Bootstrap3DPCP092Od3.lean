/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP092Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[2733/2000,2739/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp092_od3_s0_0 :
    pcp092_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_1 :
    pcp092_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_2 :
    pcp092_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_3 :
    pcp092_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_4 :
    pcp092_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_5 :
    pcp092_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_6 :
    pcp092_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_7 :
    pcp092_odBoxOk 3
      ⟨135, 136, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_8 :
    pcp092_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_9 :
    pcp092_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_10 :
    pcp092_odBoxOk 3
      ⟨275, 276, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_11 :
    pcp092_odBoxOk 3
      ⟨276, 277, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_12 :
    pcp092_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_13 :
    pcp092_odBoxOk 3
      ⟨278, 279, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_14 :
    pcp092_odBoxOk 3
      ⟨279, 280, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_15 :
    pcp092_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_16 :
    pcp092_odBoxOk 3
      ⟨281, 282, 64, 44, 18, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_17 :
    pcp092_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_18 :
    pcp092_odBoxOk 3
      ⟨565, 566, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_19 :
    pcp092_odBoxOk 3
      ⟨566, 567, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_20 :
    pcp092_odBoxOk 3
      ⟨1134, 1135, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_21 :
    pcp092_odBoxOk 3
      ⟨1135, 1136, 256, 50, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp092_od3_s0_22 :
    pcp092_odBoxOk 3
      ⟨4544, 4545, 1024, 50, 17, 5, true⟩ = true := by
  decide +kernel
def pcp092_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 15, 1, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 15, 1, true⟩,
   ⟨136, 137, 32, 44, 15, 4, true⟩, ⟨274, 275, 64, 44, 13, 1, true⟩,
   ⟨275, 276, 64, 44, 14, 1, true⟩, ⟨276, 277, 64, 44, 14, 1, true⟩,
   ⟨277, 278, 64, 44, 14, 1, true⟩, ⟨278, 279, 64, 44, 14, 1, true⟩,
   ⟨279, 280, 64, 44, 16, 1, true⟩, ⟨280, 281, 64, 44, 14, 4, true⟩,
   ⟨281, 282, 64, 44, 18, 4, true⟩, ⟨564, 565, 128, 44, 14, 4, true⟩,
   ⟨565, 566, 128, 44, 15, 4, true⟩, ⟨566, 567, 128, 44, 16, 4, true⟩,
   ⟨1134, 1135, 256, 50, 16, 4, true⟩, ⟨1135, 1136, 256, 50, 17, 5, true⟩,
   ⟨4544, 4545, 1024, 50, 17, 5, true⟩]
theorem pcp092_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 3 48 1 4545 1024 128 32 pcp092_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp092_od3_s0 :
    OnRect 1027 1030 2733 2739 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp092_alpha 48 1 3
        128 32 4545 1024) :=
  pcp092_oddSeg 3 128 32 (by decide) 4545 1024 (by decide)
    pcp092_od3_s0_boxes rfl pcp092_od3_s0_ok

theorem pcp092_od3_s1_0 :
    pcp092_odBoxOk 3
      ⟨5025, 5027, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_1 :
    pcp092_odBoxOk 3
      ⟨5027, 5031, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_2 :
    pcp092_odBoxOk 3
      ⟨5031, 5039, 1024, 44, 19, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_3 :
    pcp092_odBoxOk 3
      ⟨5039, 5047, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_4 :
    pcp092_odBoxOk 3
      ⟨5047, 5055, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_5 :
    pcp092_odBoxOk 3
      ⟨5055, 5063, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_6 :
    pcp092_odBoxOk 3
      ⟨5063, 5071, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_7 :
    pcp092_odBoxOk 3
      ⟨5071, 5079, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_8 :
    pcp092_odBoxOk 3
      ⟨5079, 5087, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_9 :
    pcp092_odBoxOk 3
      ⟨5087, 5103, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_10 :
    pcp092_odBoxOk 3
      ⟨5103, 5119, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_11 :
    pcp092_odBoxOk 3
      ⟨5119, 5135, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_12 :
    pcp092_odBoxOk 3
      ⟨5135, 5151, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_13 :
    pcp092_odBoxOk 3
      ⟨5151, 5167, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_14 :
    pcp092_odBoxOk 3
      ⟨5167, 5183, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_15 :
    pcp092_odBoxOk 3
      ⟨5183, 5199, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_16 :
    pcp092_odBoxOk 3
      ⟨5199, 5215, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_17 :
    pcp092_odBoxOk 3
      ⟨5215, 5231, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_18 :
    pcp092_odBoxOk 3
      ⟨5231, 5247, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_19 :
    pcp092_odBoxOk 3
      ⟨5247, 5279, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_20 :
    pcp092_odBoxOk 3
      ⟨5279, 5311, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_21 :
    pcp092_odBoxOk 3
      ⟨5311, 5343, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_22 :
    pcp092_odBoxOk 3
      ⟨5343, 5375, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_23 :
    pcp092_odBoxOk 3
      ⟨5375, 5407, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_24 :
    pcp092_odBoxOk 3
      ⟨5407, 5439, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_25 :
    pcp092_odBoxOk 3
      ⟨5439, 5471, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_26 :
    pcp092_odBoxOk 3
      ⟨5471, 5503, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_27 :
    pcp092_odBoxOk 3
      ⟨5503, 5535, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_28 :
    pcp092_odBoxOk 3
      ⟨5535, 5599, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_29 :
    pcp092_odBoxOk 3
      ⟨5599, 5663, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_30 :
    pcp092_odBoxOk 3
      ⟨5663, 5727, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_31 :
    pcp092_odBoxOk 3
      ⟨5727, 5791, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_32 :
    pcp092_odBoxOk 3
      ⟨5791, 5855, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_33 :
    pcp092_odBoxOk 3
      ⟨5855, 5919, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_34 :
    pcp092_odBoxOk 3
      ⟨5919, 5983, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_35 :
    pcp092_odBoxOk 3
      ⟨5983, 6047, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_36 :
    pcp092_odBoxOk 3
      ⟨6047, 6111, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_37 :
    pcp092_odBoxOk 3
      ⟨6111, 6239, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_38 :
    pcp092_odBoxOk 3
      ⟨6239, 6367, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_39 :
    pcp092_odBoxOk 3
      ⟨6367, 6495, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_40 :
    pcp092_odBoxOk 3
      ⟨6495, 6623, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_41 :
    pcp092_odBoxOk 3
      ⟨6623, 6751, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_42 :
    pcp092_odBoxOk 3
      ⟨6751, 6879, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_43 :
    pcp092_odBoxOk 3
      ⟨6879, 7007, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_44 :
    pcp092_odBoxOk 3
      ⟨7007, 7135, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_45 :
    pcp092_odBoxOk 3
      ⟨7135, 7263, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_46 :
    pcp092_odBoxOk 3
      ⟨7263, 7519, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_47 :
    pcp092_odBoxOk 3
      ⟨7519, 7775, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_48 :
    pcp092_odBoxOk 3
      ⟨7775, 8031, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_49 :
    pcp092_odBoxOk 3
      ⟨8031, 8287, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_50 :
    pcp092_odBoxOk 3
      ⟨8287, 8543, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_51 :
    pcp092_odBoxOk 3
      ⟨8543, 8799, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_52 :
    pcp092_odBoxOk 3
      ⟨8799, 9055, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_53 :
    pcp092_odBoxOk 3
      ⟨9055, 9311, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_54 :
    pcp092_odBoxOk 3
      ⟨9311, 9567, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_55 :
    pcp092_odBoxOk 3
      ⟨9567, 10079, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_56 :
    pcp092_odBoxOk 3
      ⟨10079, 10591, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_57 :
    pcp092_odBoxOk 3
      ⟨10591, 11103, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_58 :
    pcp092_odBoxOk 3
      ⟨11103, 11615, 1024, 38, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_59 :
    pcp092_odBoxOk 3
      ⟨11615, 12127, 1024, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_60 :
    pcp092_odBoxOk 3
      ⟨12127, 12639, 1024, 37, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_61 :
    pcp092_odBoxOk 3
      ⟨12639, 13151, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_62 :
    pcp092_odBoxOk 3
      ⟨13151, 13663, 1024, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_63 :
    pcp092_odBoxOk 3
      ⟨13663, 14175, 1024, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_64 :
    pcp092_odBoxOk 3
      ⟨14175, 14687, 1024, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_65 :
    pcp092_odBoxOk 3
      ⟨14687, 15711, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_66 :
    pcp092_odBoxOk 3
      ⟨15711, 16735, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_67 :
    pcp092_odBoxOk 3
      ⟨16735, 17759, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_68 :
    pcp092_odBoxOk 3
      ⟨17759, 18783, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_69 :
    pcp092_odBoxOk 3
      ⟨18783, 19807, 1024, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_70 :
    pcp092_odBoxOk 3
      ⟨19807, 20831, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_71 :
    pcp092_odBoxOk 3
      ⟨20831, 21855, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_72 :
    pcp092_odBoxOk 3
      ⟨21855, 22879, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_73 :
    pcp092_odBoxOk 3
      ⟨22879, 23903, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_74 :
    pcp092_odBoxOk 3
      ⟨23903, 24927, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_75 :
    pcp092_odBoxOk 3
      ⟨24927, 26975, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_76 :
    pcp092_odBoxOk 3
      ⟨26975, 29023, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_77 :
    pcp092_odBoxOk 3
      ⟨29023, 31071, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_78 :
    pcp092_odBoxOk 3
      ⟨31071, 33119, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_79 :
    pcp092_odBoxOk 3
      ⟨33119, 35167, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_80 :
    pcp092_odBoxOk 3
      ⟨35167, 37215, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_81 :
    pcp092_odBoxOk 3
      ⟨37215, 39263, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_82 :
    pcp092_odBoxOk 3
      ⟨39263, 41311, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_83 :
    pcp092_odBoxOk 3
      ⟨41311, 43359, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_84 :
    pcp092_odBoxOk 3
      ⟨43359, 45407, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od3_s1_85 :
    pcp092_odBoxOk 3
      ⟨45407, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp092_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5025, 5027, 1024, 50, 16, 1, false⟩, ⟨5027, 5031, 1024, 50, 16, 1, false⟩,
   ⟨5031, 5039, 1024, 44, 19, 1, false⟩, ⟨5039, 5047, 1024, 44, 16, 1, false⟩,
   ⟨5047, 5055, 1024, 44, 15, 1, false⟩, ⟨5055, 5063, 1024, 44, 14, 1, false⟩,
   ⟨5063, 5071, 1024, 44, 14, 1, false⟩, ⟨5071, 5079, 1024, 44, 14, 1, false⟩,
   ⟨5079, 5087, 1024, 44, 14, 1, false⟩, ⟨5087, 5103, 1024, 44, 16, 1, false⟩,
   ⟨5103, 5119, 1024, 44, 14, 1, false⟩, ⟨5119, 5135, 1024, 44, 14, 1, false⟩,
   ⟨5135, 5151, 1024, 43, 14, 1, false⟩, ⟨5151, 5167, 1024, 43, 13, 1, false⟩,
   ⟨5167, 5183, 1024, 43, 13, 1, false⟩, ⟨5183, 5199, 1024, 43, 12, 1, false⟩,
   ⟨5199, 5215, 1024, 43, 12, 1, false⟩, ⟨5215, 5231, 1024, 43, 12, 1, false⟩,
   ⟨5231, 5247, 1024, 43, 12, 1, false⟩, ⟨5247, 5279, 1024, 43, 14, 1, false⟩,
   ⟨5279, 5311, 1024, 43, 13, 1, false⟩, ⟨5311, 5343, 1024, 43, 12, 1, false⟩,
   ⟨5343, 5375, 1024, 43, 12, 1, false⟩, ⟨5375, 5407, 1024, 43, 11, 1, false⟩,
   ⟨5407, 5439, 1024, 43, 11, 1, false⟩, ⟨5439, 5471, 1024, 43, 11, 1, false⟩,
   ⟨5471, 5503, 1024, 43, 10, 1, false⟩, ⟨5503, 5535, 1024, 43, 10, 1, false⟩,
   ⟨5535, 5599, 1024, 43, 13, 1, false⟩, ⟨5599, 5663, 1024, 43, 11, 1, false⟩,
   ⟨5663, 5727, 1024, 43, 10, 1, false⟩, ⟨5727, 5791, 1024, 43, 10, 1, false⟩,
   ⟨5791, 5855, 1024, 43, 10, 1, false⟩, ⟨5855, 5919, 1024, 43, 9, 1, false⟩,
   ⟨5919, 5983, 1024, 43, 9, 1, false⟩, ⟨5983, 6047, 1024, 43, 9, 1, false⟩,
   ⟨6047, 6111, 1024, 43, 8, 1, false⟩, ⟨6111, 6239, 1024, 43, 11, 1, false⟩,
   ⟨6239, 6367, 1024, 42, 9, 1, false⟩, ⟨6367, 6495, 1024, 42, 9, 1, false⟩,
   ⟨6495, 6623, 1024, 42, 8, 1, false⟩, ⟨6623, 6751, 1024, 42, 8, 1, false⟩,
   ⟨6751, 6879, 1024, 42, 7, 1, false⟩, ⟨6879, 7007, 1024, 42, 7, 1, false⟩,
   ⟨7007, 7135, 1024, 42, 7, 1, false⟩, ⟨7135, 7263, 1024, 42, 7, 1, false⟩,
   ⟨7263, 7519, 1024, 41, 9, 1, false⟩, ⟨7519, 7775, 1024, 41, 7, 1, false⟩,
   ⟨7775, 8031, 1024, 41, 7, 1, false⟩, ⟨8031, 8287, 1024, 41, 7, 1, false⟩,
   ⟨8287, 8543, 1024, 40, 6, 1, false⟩, ⟨8543, 8799, 1024, 40, 6, 1, false⟩,
   ⟨8799, 9055, 1024, 40, 6, 1, false⟩, ⟨9055, 9311, 1024, 40, 5, 1, false⟩,
   ⟨9311, 9567, 1024, 39, 5, 1, false⟩, ⟨9567, 10079, 1024, 39, 8, 1, false⟩,
   ⟨10079, 10591, 1024, 39, 7, 1, false⟩, ⟨10591, 11103, 1024, 38, 6, 1, false⟩,
   ⟨11103, 11615, 1024, 38, 7, 0, false⟩, ⟨11615, 12127, 1024, 37, 6, 0, false⟩]
def pcp092_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨12127, 12639, 1024, 37, 5, 0, false⟩, ⟨12639, 13151, 1024, 36, 5, 0, false⟩,
   ⟨13151, 13663, 1024, 36, 5, 0, false⟩, ⟨13663, 14175, 1024, 35, 4, 0, false⟩,
   ⟨14175, 14687, 1024, 35, 4, 0, false⟩, ⟨14687, 15711, 1024, 34, 8, 1, false⟩,
   ⟨15711, 16735, 1024, 33, 6, 0, false⟩, ⟨16735, 17759, 1024, 32, 5, 0, false⟩,
   ⟨17759, 18783, 1024, 31, 5, 0, false⟩, ⟨18783, 19807, 1024, 30, 4, 0, false⟩,
   ⟨19807, 20831, 1024, 29, 4, 0, false⟩, ⟨20831, 21855, 1024, 28, 4, 0, false⟩,
   ⟨21855, 22879, 1024, 27, 4, 0, false⟩, ⟨22879, 23903, 1024, 26, 4, 0, false⟩,
   ⟨23903, 24927, 1024, 25, 4, 0, false⟩, ⟨24927, 26975, 1024, 24, 7, 0, false⟩,
   ⟨26975, 29023, 1024, 22, 6, 0, false⟩, ⟨29023, 31071, 1024, 20, 5, 0, false⟩,
   ⟨31071, 33119, 1024, 18, 5, 0, false⟩, ⟨33119, 35167, 1024, 16, 4, 0, false⟩,
   ⟨35167, 37215, 1024, 14, 4, 0, false⟩, ⟨37215, 39263, 1024, 12, 4, 0, false⟩,
   ⟨39263, 41311, 1024, 10, 4, 0, false⟩, ⟨41311, 43359, 1024, 8, 4, 0, false⟩,
   ⟨43359, 45407, 1024, 6, 4, 0, false⟩, ⟨45407, 49152, 1024, 4, 4, 0, false⟩]
def pcp092_od3_s1_boxes : List OddFastBox :=
  pcp092_od3_s1_boxes_c0 ++ pcp092_od3_s1_boxes_c1
private theorem pcp092_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 3 48 1 49152 1024
      12127 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 3 48 1 49152 1024
      5025 1024 (pcp092_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_59 <|
  hr
private theorem pcp092_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 3 48 1 49152 1024
      12127 1024 pcp092_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od3_s1_85 <|
  checkOddSegFast_nil (by decide)
theorem pcp092_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 3 48 1 49152 1024
      5025 1024 pcp092_od3_s1_boxes = true :=
  pcp092_od3_s1_ok_s0 <|
  pcp092_od3_s1_ok_last

theorem pcp092_od3_s1 :
    OnRect 1027 1030 2733 2739 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp092_alpha 48 1 3
        5025 1024 49152 1024) :=
  pcp092_oddSeg 3 5025 1024 (by decide) 49152 1024 (by decide)
    pcp092_od3_s1_boxes rfl pcp092_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
