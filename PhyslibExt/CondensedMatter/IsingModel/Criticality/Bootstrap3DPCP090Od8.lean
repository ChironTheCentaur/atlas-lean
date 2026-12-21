/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP090Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[1103/800,2211/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp090_od8_s0_0 :
    pcp090_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_1 :
    pcp090_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_2 :
    pcp090_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_3 :
    pcp090_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_4 :
    pcp090_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_5 :
    pcp090_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_6 :
    pcp090_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_7 :
    pcp090_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_8 :
    pcp090_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_9 :
    pcp090_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_10 :
    pcp090_odBoxOk 8
      ⟨158, 159, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_11 :
    pcp090_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_12 :
    pcp090_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_13 :
    pcp090_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_14 :
    pcp090_odBoxOk 8
      ⟨321, 322, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_15 :
    pcp090_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_16 :
    pcp090_odBoxOk 8
      ⟨645, 646, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_17 :
    pcp090_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_18 :
    pcp090_odBoxOk 8
      ⟨647, 648, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_19 :
    pcp090_odBoxOk 8
      ⟨648, 649, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_20 :
    pcp090_odBoxOk 8
      ⟨1298, 1299, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_21 :
    pcp090_odBoxOk 8
      ⟨1299, 1300, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s0_22 :
    pcp090_odBoxOk 8
      ⟨2600, 2601, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
def pcp090_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 8, 1, true⟩, ⟨73, 74, 8, 39, 8, 1, true⟩, ⟨74, 75, 8, 39, 8, 1, true⟩,
   ⟨75, 76, 8, 39, 9, 1, true⟩, ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 8, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨158, 159, 16, 39, 12, 1, false⟩, ⟨318, 319, 32, 39, 9, 1, false⟩,
   ⟨319, 320, 32, 39, 9, 1, false⟩, ⟨320, 321, 32, 38, 10, 1, false⟩,
   ⟨321, 322, 32, 38, 11, 1, false⟩, ⟨644, 645, 64, 38, 10, 1, false⟩,
   ⟨645, 646, 64, 38, 10, 1, false⟩, ⟨646, 647, 64, 38, 11, 1, false⟩,
   ⟨647, 648, 64, 38, 11, 1, false⟩, ⟨648, 649, 64, 38, 13, 1, false⟩,
   ⟨1298, 1299, 128, 38, 12, 1, false⟩, ⟨1299, 1300, 128, 38, 13, 1, false⟩,
   ⟨2600, 2601, 256, 44, 16, 1, false⟩]
theorem pcp090_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 8 48 1 2601 256 72 8 pcp090_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s0_22 <|
  checkOddSegFast_nil (by decide)

theorem pcp090_od8_s0 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 8
        72 8 2601 256) :=
  pcp090_oddSeg 8 72 8 (by decide) 2601 256 (by decide)
    pcp090_od8_s0_boxes rfl pcp090_od8_s0_ok

theorem pcp090_od8_s1_0 :
    pcp090_odBoxOk 8
      ⟨2613, 2615, 256, 38, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_1 :
    pcp090_odBoxOk 8
      ⟨2615, 2617, 256, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_2 :
    pcp090_odBoxOk 8
      ⟨2617, 2621, 256, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_3 :
    pcp090_odBoxOk 8
      ⟨2621, 2625, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_4 :
    pcp090_odBoxOk 8
      ⟨2625, 2629, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_5 :
    pcp090_odBoxOk 8
      ⟨2629, 2633, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_6 :
    pcp090_odBoxOk 8
      ⟨2633, 2641, 256, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_7 :
    pcp090_odBoxOk 8
      ⟨2641, 2649, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_8 :
    pcp090_odBoxOk 8
      ⟨2649, 2657, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_9 :
    pcp090_odBoxOk 8
      ⟨2657, 2665, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_10 :
    pcp090_odBoxOk 8
      ⟨2665, 2673, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_11 :
    pcp090_odBoxOk 8
      ⟨2673, 2681, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_12 :
    pcp090_odBoxOk 8
      ⟨2681, 2697, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_13 :
    pcp090_odBoxOk 8
      ⟨2697, 2713, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_14 :
    pcp090_odBoxOk 8
      ⟨2713, 2729, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_15 :
    pcp090_odBoxOk 8
      ⟨2729, 2745, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_16 :
    pcp090_odBoxOk 8
      ⟨2745, 2761, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_17 :
    pcp090_odBoxOk 8
      ⟨2761, 2777, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_18 :
    pcp090_odBoxOk 8
      ⟨2777, 2793, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_19 :
    pcp090_odBoxOk 8
      ⟨2793, 2809, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_20 :
    pcp090_odBoxOk 8
      ⟨2809, 2825, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_21 :
    pcp090_odBoxOk 8
      ⟨2825, 2857, 256, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_22 :
    pcp090_odBoxOk 8
      ⟨2857, 2889, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_23 :
    pcp090_odBoxOk 8
      ⟨2889, 2921, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_24 :
    pcp090_odBoxOk 8
      ⟨2921, 2953, 256, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_25 :
    pcp090_odBoxOk 8
      ⟨2953, 2985, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_26 :
    pcp090_odBoxOk 8
      ⟨2985, 3017, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_27 :
    pcp090_odBoxOk 8
      ⟨3017, 3049, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_28 :
    pcp090_odBoxOk 8
      ⟨3049, 3081, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_29 :
    pcp090_odBoxOk 8
      ⟨3081, 3113, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_30 :
    pcp090_odBoxOk 8
      ⟨3113, 3145, 256, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_31 :
    pcp090_odBoxOk 8
      ⟨3145, 3177, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_32 :
    pcp090_odBoxOk 8
      ⟨3177, 3209, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_33 :
    pcp090_odBoxOk 8
      ⟨3209, 3241, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_34 :
    pcp090_odBoxOk 8
      ⟨3241, 3273, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_35 :
    pcp090_odBoxOk 8
      ⟨3273, 3305, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_36 :
    pcp090_odBoxOk 8
      ⟨3305, 3369, 256, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_37 :
    pcp090_odBoxOk 8
      ⟨3369, 3433, 256, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_38 :
    pcp090_odBoxOk 8
      ⟨3433, 3497, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_39 :
    pcp090_odBoxOk 8
      ⟨3497, 3561, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_40 :
    pcp090_odBoxOk 8
      ⟨3561, 3625, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_41 :
    pcp090_odBoxOk 8
      ⟨3625, 3689, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_42 :
    pcp090_odBoxOk 8
      ⟨3689, 3753, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_43 :
    pcp090_odBoxOk 8
      ⟨3753, 3817, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_44 :
    pcp090_odBoxOk 8
      ⟨3817, 3881, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_45 :
    pcp090_odBoxOk 8
      ⟨3881, 3945, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_46 :
    pcp090_odBoxOk 8
      ⟨3945, 4009, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_47 :
    pcp090_odBoxOk 8
      ⟨4009, 4073, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_48 :
    pcp090_odBoxOk 8
      ⟨4073, 4137, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_49 :
    pcp090_odBoxOk 8
      ⟨4137, 4201, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_50 :
    pcp090_odBoxOk 8
      ⟨4201, 4329, 256, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_51 :
    pcp090_odBoxOk 8
      ⟨4329, 4457, 256, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_52 :
    pcp090_odBoxOk 8
      ⟨4457, 4585, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_53 :
    pcp090_odBoxOk 8
      ⟨4585, 4713, 256, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_54 :
    pcp090_odBoxOk 8
      ⟨4713, 4841, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_55 :
    pcp090_odBoxOk 8
      ⟨4841, 4969, 256, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_56 :
    pcp090_odBoxOk 8
      ⟨4969, 5097, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_57 :
    pcp090_odBoxOk 8
      ⟨5097, 5225, 256, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_58 :
    pcp090_odBoxOk 8
      ⟨5225, 5353, 256, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_59 :
    pcp090_odBoxOk 8
      ⟨5353, 5481, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_60 :
    pcp090_odBoxOk 8
      ⟨5481, 5609, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_61 :
    pcp090_odBoxOk 8
      ⟨5609, 5737, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_62 :
    pcp090_odBoxOk 8
      ⟨5737, 5993, 256, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_63 :
    pcp090_odBoxOk 8
      ⟨5993, 6249, 256, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_64 :
    pcp090_odBoxOk 8
      ⟨6249, 6505, 256, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_65 :
    pcp090_odBoxOk 8
      ⟨6505, 6761, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_66 :
    pcp090_odBoxOk 8
      ⟨6761, 7017, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_67 :
    pcp090_odBoxOk 8
      ⟨7017, 7273, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_68 :
    pcp090_odBoxOk 8
      ⟨7273, 7529, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_69 :
    pcp090_odBoxOk 8
      ⟨7529, 7785, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_70 :
    pcp090_odBoxOk 8
      ⟨7785, 8041, 256, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_71 :
    pcp090_odBoxOk 8
      ⟨8041, 8297, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_72 :
    pcp090_odBoxOk 8
      ⟨8297, 8553, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_73 :
    pcp090_odBoxOk 8
      ⟨8553, 8809, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_74 :
    pcp090_odBoxOk 8
      ⟨8809, 9065, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_75 :
    pcp090_odBoxOk 8
      ⟨9065, 9577, 256, 13, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_76 :
    pcp090_odBoxOk 8
      ⟨9577, 10089, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_77 :
    pcp090_odBoxOk 8
      ⟨10089, 10601, 256, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_78 :
    pcp090_odBoxOk 8
      ⟨10601, 11113, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_79 :
    pcp090_odBoxOk 8
      ⟨11113, 11625, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp090_od8_s1_80 :
    pcp090_odBoxOk 8
      ⟨11625, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp090_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨2613, 2615, 256, 38, 14, 1, false⟩, ⟨2615, 2617, 256, 38, 12, 1, false⟩,
   ⟨2617, 2621, 256, 38, 13, 1, false⟩, ⟨2621, 2625, 256, 38, 11, 1, false⟩,
   ⟨2625, 2629, 256, 38, 11, 1, false⟩, ⟨2629, 2633, 256, 38, 10, 1, false⟩,
   ⟨2633, 2641, 256, 38, 11, 1, false⟩, ⟨2641, 2649, 256, 38, 10, 1, false⟩,
   ⟨2649, 2657, 256, 38, 9, 1, false⟩, ⟨2657, 2665, 256, 38, 9, 1, false⟩,
   ⟨2665, 2673, 256, 38, 9, 1, false⟩, ⟨2673, 2681, 256, 38, 9, 1, false⟩,
   ⟨2681, 2697, 256, 38, 10, 1, false⟩, ⟨2697, 2713, 256, 38, 9, 1, false⟩,
   ⟨2713, 2729, 256, 38, 9, 1, false⟩, ⟨2729, 2745, 256, 38, 8, 1, false⟩,
   ⟨2745, 2761, 256, 38, 8, 1, false⟩, ⟨2761, 2777, 256, 38, 8, 1, false⟩,
   ⟨2777, 2793, 256, 38, 7, 1, false⟩, ⟨2793, 2809, 256, 38, 7, 1, false⟩,
   ⟨2809, 2825, 256, 38, 7, 1, false⟩, ⟨2825, 2857, 256, 37, 10, 1, false⟩,
   ⟨2857, 2889, 256, 37, 8, 1, false⟩, ⟨2889, 2921, 256, 37, 8, 1, false⟩,
   ⟨2921, 2953, 256, 37, 8, 1, false⟩, ⟨2953, 2985, 256, 37, 7, 1, false⟩,
   ⟨2985, 3017, 256, 37, 7, 1, false⟩, ⟨3017, 3049, 256, 37, 7, 1, false⟩,
   ⟨3049, 3081, 256, 37, 7, 1, false⟩, ⟨3081, 3113, 256, 36, 7, 1, false⟩,
   ⟨3113, 3145, 256, 36, 7, 1, false⟩, ⟨3145, 3177, 256, 36, 6, 1, false⟩,
   ⟨3177, 3209, 256, 36, 6, 1, false⟩, ⟨3209, 3241, 256, 36, 6, 1, false⟩,
   ⟨3241, 3273, 256, 36, 6, 1, false⟩, ⟨3273, 3305, 256, 36, 6, 1, false⟩,
   ⟨3305, 3369, 256, 36, 11, 1, false⟩, ⟨3369, 3433, 256, 35, 8, 1, false⟩,
   ⟨3433, 3497, 256, 35, 7, 1, false⟩, ⟨3497, 3561, 256, 35, 7, 1, false⟩,
   ⟨3561, 3625, 256, 35, 6, 1, false⟩, ⟨3625, 3689, 256, 34, 6, 1, false⟩,
   ⟨3689, 3753, 256, 34, 6, 1, false⟩, ⟨3753, 3817, 256, 34, 6, 1, false⟩,
   ⟨3817, 3881, 256, 34, 6, 1, false⟩, ⟨3881, 3945, 256, 33, 6, 1, false⟩,
   ⟨3945, 4009, 256, 33, 5, 1, false⟩, ⟨4009, 4073, 256, 33, 5, 1, false⟩,
   ⟨4073, 4137, 256, 33, 5, 1, false⟩, ⟨4137, 4201, 256, 32, 5, 1, false⟩,
   ⟨4201, 4329, 256, 32, 8, 1, false⟩, ⟨4329, 4457, 256, 32, 7, 1, false⟩,
   ⟨4457, 4585, 256, 31, 6, 1, false⟩, ⟨4585, 4713, 256, 31, 6, 1, false⟩,
   ⟨4713, 4841, 256, 30, 6, 1, false⟩, ⟨4841, 4969, 256, 30, 5, 1, false⟩,
   ⟨4969, 5097, 256, 29, 5, 1, false⟩, ⟨5097, 5225, 256, 29, 5, 1, false⟩,
   ⟨5225, 5353, 256, 28, 5, 1, false⟩, ⟨5353, 5481, 256, 28, 6, 0, false⟩]
def pcp090_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨5481, 5609, 256, 27, 5, 0, false⟩, ⟨5609, 5737, 256, 27, 5, 0, false⟩,
   ⟨5737, 5993, 256, 26, 8, 1, false⟩, ⟨5993, 6249, 256, 25, 6, 1, false⟩,
   ⟨6249, 6505, 256, 24, 7, 0, false⟩, ⟨6505, 6761, 256, 23, 6, 0, false⟩,
   ⟨6761, 7017, 256, 22, 5, 0, false⟩, ⟨7017, 7273, 256, 21, 5, 0, false⟩,
   ⟨7273, 7529, 256, 20, 5, 0, false⟩, ⟨7529, 7785, 256, 19, 5, 0, false⟩,
   ⟨7785, 8041, 256, 18, 5, 0, false⟩, ⟨8041, 8297, 256, 17, 5, 0, false⟩,
   ⟨8297, 8553, 256, 16, 4, 0, false⟩, ⟨8553, 8809, 256, 15, 4, 0, false⟩,
   ⟨8809, 9065, 256, 14, 4, 0, false⟩, ⟨9065, 9577, 256, 13, 6, 1, false⟩,
   ⟨9577, 10089, 256, 11, 6, 0, false⟩, ⟨10089, 10601, 256, 9, 6, 0, false⟩,
   ⟨10601, 11113, 256, 7, 5, 0, false⟩, ⟨11113, 11625, 256, 5, 4, 0, false⟩,
   ⟨11625, 12288, 256, 3, 3, 0, false⟩]
def pcp090_od8_s1_boxes : List OddFastBox :=
  pcp090_od8_s1_boxes_c0 ++ pcp090_od8_s1_boxes_c1
private theorem pcp090_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 8 48 1 12288 256
      5481 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 8 48 1 12288 256
      2613 256 (pcp090_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_59 <|
  hr
private theorem pcp090_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 8 48 1 12288 256
      5481 256 pcp090_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp090_od8_s1_80 <|
  checkOddSegFast_nil (by decide)
theorem pcp090_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp090_pPos pcp090_pNeg pcp090_pPosCol pcp090_pNegCol
      4120 4136 11030 11055 8000 8 48 1 12288 256
      2613 256 pcp090_od8_s1_boxes = true :=
  pcp090_od8_s1_ok_s0 <|
  pcp090_od8_s1_ok_last

theorem pcp090_od8_s1 :
    OnRect 4120 4136 11030 11055 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp090_alpha 48 1 8
        2613 256 12288 256) :=
  pcp090_oddSeg 8 2613 256 (by decide) 12288 256 (by decide)
    pcp090_od8_s1_boxes rfl pcp090_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
