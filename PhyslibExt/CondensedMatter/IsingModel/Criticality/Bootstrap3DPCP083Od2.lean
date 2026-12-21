/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP083Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[249/200,251/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp083_od2_s0_0 :
    pcp083_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od2_s0_1 :
    pcp083_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od2_s0_2 :
    pcp083_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od2_s0_3 :
    pcp083_odBoxOk 2
      ⟨102, 103, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp083_od2_s0_4 :
    pcp083_odBoxOk 2
      ⟨103, 104, 32, 45, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od2_s0_5 :
    pcp083_odBoxOk 2
      ⟨832, 833, 256, 51, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp083_od2_s0_6 :
    pcp083_odBoxOk 2
      ⟨1666, 1667, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp083_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 12, 4, true⟩,
   ⟨102, 103, 32, 45, 13, 1, true⟩, ⟨103, 104, 32, 45, 16, 4, true⟩,
   ⟨832, 833, 256, 51, 14, 4, true⟩, ⟨1666, 1667, 512, 51, 15, 4, true⟩]
theorem pcp083_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 2 48 1 1667 512 48 16 pcp083_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp083_od2_s0 :
    OnRect 1024 1027 2490 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp083_alpha 48 1 2
        48 16 1667 512) :=
  pcp083_oddSeg 2 48 16 (by decide) 1667 512 (by decide)
    pcp083_od2_s0_boxes rfl pcp083_od2_s0_ok

theorem pcp083_od2_s1_0 :
    pcp083_odBoxOk 2
      ⟨2443, 2445, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_1 :
    pcp083_odBoxOk 2
      ⟨2445, 2449, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_2 :
    pcp083_odBoxOk 2
      ⟨2449, 2457, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_3 :
    pcp083_odBoxOk 2
      ⟨2457, 2473, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_4 :
    pcp083_odBoxOk 2
      ⟨2473, 2489, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_5 :
    pcp083_odBoxOk 2
      ⟨2489, 2505, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_6 :
    pcp083_odBoxOk 2
      ⟨2505, 2537, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_7 :
    pcp083_odBoxOk 2
      ⟨2537, 2569, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_8 :
    pcp083_odBoxOk 2
      ⟨2569, 2601, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_9 :
    pcp083_odBoxOk 2
      ⟨2601, 2633, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_10 :
    pcp083_odBoxOk 2
      ⟨2633, 2665, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_11 :
    pcp083_odBoxOk 2
      ⟨2665, 2697, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_12 :
    pcp083_odBoxOk 2
      ⟨2697, 2729, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_13 :
    pcp083_odBoxOk 2
      ⟨2729, 2793, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_14 :
    pcp083_odBoxOk 2
      ⟨2793, 2857, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_15 :
    pcp083_odBoxOk 2
      ⟨2857, 2921, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_16 :
    pcp083_odBoxOk 2
      ⟨2921, 2985, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_17 :
    pcp083_odBoxOk 2
      ⟨2985, 3049, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_18 :
    pcp083_odBoxOk 2
      ⟨3049, 3113, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_19 :
    pcp083_odBoxOk 2
      ⟨3113, 3177, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_20 :
    pcp083_odBoxOk 2
      ⟨3177, 3241, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_21 :
    pcp083_odBoxOk 2
      ⟨3241, 3305, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_22 :
    pcp083_odBoxOk 2
      ⟨3305, 3433, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_23 :
    pcp083_odBoxOk 2
      ⟨3433, 3561, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_24 :
    pcp083_odBoxOk 2
      ⟨3561, 3689, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_25 :
    pcp083_odBoxOk 2
      ⟨3689, 3817, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_26 :
    pcp083_odBoxOk 2
      ⟨3817, 3945, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_27 :
    pcp083_odBoxOk 2
      ⟨3945, 4073, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_28 :
    pcp083_odBoxOk 2
      ⟨4073, 4201, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_29 :
    pcp083_odBoxOk 2
      ⟨4201, 4329, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_30 :
    pcp083_odBoxOk 2
      ⟨4329, 4457, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_31 :
    pcp083_odBoxOk 2
      ⟨4457, 4585, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_32 :
    pcp083_odBoxOk 2
      ⟨4585, 4713, 512, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_33 :
    pcp083_odBoxOk 2
      ⟨4713, 4841, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_34 :
    pcp083_odBoxOk 2
      ⟨4841, 4969, 512, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_35 :
    pcp083_odBoxOk 2
      ⟨4969, 5225, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_36 :
    pcp083_odBoxOk 2
      ⟨5225, 5481, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_37 :
    pcp083_odBoxOk 2
      ⟨5481, 5737, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_38 :
    pcp083_odBoxOk 2
      ⟨5737, 5993, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_39 :
    pcp083_odBoxOk 2
      ⟨5993, 6249, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_40 :
    pcp083_odBoxOk 2
      ⟨6249, 6505, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_41 :
    pcp083_odBoxOk 2
      ⟨6505, 6761, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_42 :
    pcp083_odBoxOk 2
      ⟨6761, 7017, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_43 :
    pcp083_odBoxOk 2
      ⟨7017, 7273, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_44 :
    pcp083_odBoxOk 2
      ⟨7273, 7529, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_45 :
    pcp083_odBoxOk 2
      ⟨7529, 7785, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_46 :
    pcp083_odBoxOk 2
      ⟨7785, 8041, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_47 :
    pcp083_odBoxOk 2
      ⟨8041, 8297, 512, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_48 :
    pcp083_odBoxOk 2
      ⟨8297, 8809, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_49 :
    pcp083_odBoxOk 2
      ⟨8809, 9321, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_50 :
    pcp083_odBoxOk 2
      ⟨9321, 9833, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_51 :
    pcp083_odBoxOk 2
      ⟨9833, 10345, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_52 :
    pcp083_odBoxOk 2
      ⟨10345, 10857, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_53 :
    pcp083_odBoxOk 2
      ⟨10857, 11369, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_54 :
    pcp083_odBoxOk 2
      ⟨11369, 11881, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_55 :
    pcp083_odBoxOk 2
      ⟨11881, 12393, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_56 :
    pcp083_odBoxOk 2
      ⟨12393, 12905, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_57 :
    pcp083_odBoxOk 2
      ⟨12905, 13417, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_58 :
    pcp083_odBoxOk 2
      ⟨13417, 13929, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_59 :
    pcp083_odBoxOk 2
      ⟨13929, 14953, 512, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_60 :
    pcp083_odBoxOk 2
      ⟨14953, 15977, 512, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_61 :
    pcp083_odBoxOk 2
      ⟨15977, 17001, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_62 :
    pcp083_odBoxOk 2
      ⟨17001, 18025, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_63 :
    pcp083_odBoxOk 2
      ⟨18025, 19049, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_64 :
    pcp083_odBoxOk 2
      ⟨19049, 20073, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_65 :
    pcp083_odBoxOk 2
      ⟨20073, 21097, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_66 :
    pcp083_odBoxOk 2
      ⟨21097, 22121, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_67 :
    pcp083_odBoxOk 2
      ⟨22121, 23145, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp083_od2_s1_68 :
    pcp083_odBoxOk 2
      ⟨23145, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp083_od2_s1_boxes : List OddFastBox :=
  [⟨2443, 2445, 512, 50, 13, 1, false⟩, ⟨2445, 2449, 512, 44, 13, 1, false⟩,
   ⟨2449, 2457, 512, 44, 13, 1, false⟩, ⟨2457, 2473, 512, 44, 13, 1, false⟩,
   ⟨2473, 2489, 512, 44, 12, 1, false⟩, ⟨2489, 2505, 512, 44, 11, 1, false⟩,
   ⟨2505, 2537, 512, 44, 13, 1, false⟩, ⟨2537, 2569, 512, 44, 11, 1, false⟩,
   ⟨2569, 2601, 512, 43, 11, 1, false⟩, ⟨2601, 2633, 512, 43, 10, 1, false⟩,
   ⟨2633, 2665, 512, 43, 10, 1, false⟩, ⟨2665, 2697, 512, 43, 9, 1, false⟩,
   ⟨2697, 2729, 512, 43, 9, 1, false⟩, ⟨2729, 2793, 512, 43, 11, 1, false⟩,
   ⟨2793, 2857, 512, 43, 10, 1, false⟩, ⟨2857, 2921, 512, 43, 9, 1, false⟩,
   ⟨2921, 2985, 512, 43, 9, 1, false⟩, ⟨2985, 3049, 512, 43, 8, 1, false⟩,
   ⟨3049, 3113, 512, 43, 8, 1, false⟩, ⟨3113, 3177, 512, 42, 7, 1, false⟩,
   ⟨3177, 3241, 512, 42, 7, 1, false⟩, ⟨3241, 3305, 512, 42, 7, 1, false⟩,
   ⟨3305, 3433, 512, 42, 10, 1, false⟩, ⟨3433, 3561, 512, 42, 8, 1, false⟩,
   ⟨3561, 3689, 512, 42, 8, 1, false⟩, ⟨3689, 3817, 512, 41, 7, 1, false⟩,
   ⟨3817, 3945, 512, 41, 7, 1, false⟩, ⟨3945, 4073, 512, 41, 7, 1, false⟩,
   ⟨4073, 4201, 512, 41, 7, 1, false⟩, ⟨4201, 4329, 512, 40, 6, 1, false⟩,
   ⟨4329, 4457, 512, 40, 6, 1, false⟩, ⟨4457, 4585, 512, 40, 6, 1, false⟩,
   ⟨4585, 4713, 512, 40, 5, 1, false⟩, ⟨4713, 4841, 512, 39, 5, 1, false⟩,
   ⟨4841, 4969, 512, 39, 5, 1, false⟩, ⟨4969, 5225, 512, 39, 9, 1, false⟩,
   ⟨5225, 5481, 512, 38, 7, 1, false⟩, ⟨5481, 5737, 512, 38, 7, 1, false⟩,
   ⟨5737, 5993, 512, 37, 6, 1, false⟩, ⟨5993, 6249, 512, 37, 6, 1, false⟩,
   ⟨6249, 6505, 512, 36, 5, 1, false⟩, ⟨6505, 6761, 512, 36, 5, 1, false⟩,
   ⟨6761, 7017, 512, 35, 5, 1, false⟩, ⟨7017, 7273, 512, 35, 5, 1, false⟩,
   ⟨7273, 7529, 512, 34, 5, 1, false⟩, ⟨7529, 7785, 512, 34, 5, 1, false⟩,
   ⟨7785, 8041, 512, 33, 5, 1, false⟩, ⟨8041, 8297, 512, 33, 4, 1, false⟩,
   ⟨8297, 8809, 512, 32, 8, 1, false⟩, ⟨8809, 9321, 512, 31, 6, 1, false⟩,
   ⟨9321, 9833, 512, 30, 5, 1, false⟩, ⟨9833, 10345, 512, 29, 5, 1, false⟩,
   ⟨10345, 10857, 512, 28, 6, 0, false⟩, ⟨10857, 11369, 512, 27, 5, 0, false⟩,
   ⟨11369, 11881, 512, 26, 5, 0, false⟩, ⟨11881, 12393, 512, 25, 5, 0, false⟩,
   ⟨12393, 12905, 512, 24, 4, 0, false⟩, ⟨12905, 13417, 512, 23, 4, 0, false⟩,
   ⟨13417, 13929, 512, 22, 4, 0, false⟩, ⟨13929, 14953, 512, 21, 7, 1, false⟩,
   ⟨14953, 15977, 512, 19, 6, 0, false⟩, ⟨15977, 17001, 512, 17, 5, 0, false⟩,
   ⟨17001, 18025, 512, 15, 5, 0, false⟩, ⟨18025, 19049, 512, 13, 5, 0, false⟩,
   ⟨19049, 20073, 512, 11, 5, 0, false⟩, ⟨20073, 21097, 512, 9, 4, 0, false⟩,
   ⟨21097, 22121, 512, 7, 4, 0, false⟩, ⟨22121, 23145, 512, 5, 4, 0, false⟩,
   ⟨23145, 24576, 512, 3, 3, 0, false⟩]
theorem pcp083_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp083_pPos pcp083_pNeg pcp083_pPosCol pcp083_pNegCol
      1024 1027 2490 2510 2000 2 48 1 24576 512 2443 512 pcp083_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp083_od2_s1_68 <|
  checkOddSegFast_nil (by decide)

theorem pcp083_od2_s1 :
    OnRect 1024 1027 2490 2510 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp083_alpha 48 1 2
        2443 512 24576 512) :=
  pcp083_oddSeg 2 2443 512 (by decide) 24576 512 (by decide)
    pcp083_od2_s1_boxes rfl pcp083_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
