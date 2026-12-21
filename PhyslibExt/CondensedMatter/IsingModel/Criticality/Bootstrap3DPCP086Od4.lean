/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP086Core

/-!
# Parent Odd Continuum Chunk 4 for `[64/125,1027/2000]x[261/200,263/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp086_od4_s0_0 :
    pcp086_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_1 :
    pcp086_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_2 :
    pcp086_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_3 :
    pcp086_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_4 :
    pcp086_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_5 :
    pcp086_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_6 :
    pcp086_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_7 :
    pcp086_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_8 :
    pcp086_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_9 :
    pcp086_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_10 :
    pcp086_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_11 :
    pcp086_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_12 :
    pcp086_odBoxOk 4
      ⟨376, 377, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_13 :
    pcp086_odBoxOk 4
      ⟨377, 378, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_14 :
    pcp086_odBoxOk 4
      ⟨756, 757, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s0_15 :
    pcp086_odBoxOk 4
      ⟨3028, 3029, 512, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp086_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 10, 1, false⟩, ⟨91, 92, 16, 43, 11, 1, false⟩,
   ⟨184, 185, 32, 43, 9, 1, false⟩, ⟨185, 186, 32, 43, 10, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 11, 1, false⟩,
   ⟨376, 377, 64, 43, 11, 1, false⟩, ⟨377, 378, 64, 43, 12, 1, false⟩,
   ⟨756, 757, 128, 43, 13, 1, false⟩, ⟨3028, 3029, 512, 49, 15, 1, false⟩]
theorem pcp086_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 4 48 1 3029 512 40 8 pcp086_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s0_15 <|
  checkOddSegFast_nil (by decide)

theorem pcp086_od4_s0 :
    OnRect 1024 1027 2610 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp086_alpha 48 1 4
        40 8 3029 512) :=
  pcp086_oddSeg 4 40 8 (by decide) 3029 512 (by decide)
    pcp086_od4_s0_boxes rfl pcp086_od4_s0_ok

theorem pcp086_od4_s1_0 :
    pcp086_odBoxOk 4
      ⟨3189, 3191, 512, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_1 :
    pcp086_odBoxOk 4
      ⟨3191, 3195, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_2 :
    pcp086_odBoxOk 4
      ⟨3195, 3203, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_3 :
    pcp086_odBoxOk 4
      ⟨3203, 3219, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_4 :
    pcp086_odBoxOk 4
      ⟨3219, 3235, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_5 :
    pcp086_odBoxOk 4
      ⟨3235, 3251, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_6 :
    pcp086_odBoxOk 4
      ⟨3251, 3283, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_7 :
    pcp086_odBoxOk 4
      ⟨3283, 3315, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_8 :
    pcp086_odBoxOk 4
      ⟨3315, 3347, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_9 :
    pcp086_odBoxOk 4
      ⟨3347, 3379, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_10 :
    pcp086_odBoxOk 4
      ⟨3379, 3411, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_11 :
    pcp086_odBoxOk 4
      ⟨3411, 3443, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_12 :
    pcp086_odBoxOk 4
      ⟨3443, 3475, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_13 :
    pcp086_odBoxOk 4
      ⟨3475, 3507, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_14 :
    pcp086_odBoxOk 4
      ⟨3507, 3571, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_15 :
    pcp086_odBoxOk 4
      ⟨3571, 3635, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_16 :
    pcp086_odBoxOk 4
      ⟨3635, 3699, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_17 :
    pcp086_odBoxOk 4
      ⟨3699, 3763, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_18 :
    pcp086_odBoxOk 4
      ⟨3763, 3827, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_19 :
    pcp086_odBoxOk 4
      ⟨3827, 3891, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_20 :
    pcp086_odBoxOk 4
      ⟨3891, 3955, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_21 :
    pcp086_odBoxOk 4
      ⟨3955, 4019, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_22 :
    pcp086_odBoxOk 4
      ⟨4019, 4083, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_23 :
    pcp086_odBoxOk 4
      ⟨4083, 4147, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_24 :
    pcp086_odBoxOk 4
      ⟨4147, 4211, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_25 :
    pcp086_odBoxOk 4
      ⟨4211, 4275, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_26 :
    pcp086_odBoxOk 4
      ⟨4275, 4339, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_27 :
    pcp086_odBoxOk 4
      ⟨4339, 4403, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_28 :
    pcp086_odBoxOk 4
      ⟨4403, 4467, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_29 :
    pcp086_odBoxOk 4
      ⟨4467, 4531, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_30 :
    pcp086_odBoxOk 4
      ⟨4531, 4595, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_31 :
    pcp086_odBoxOk 4
      ⟨4595, 4659, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_32 :
    pcp086_odBoxOk 4
      ⟨4659, 4723, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_33 :
    pcp086_odBoxOk 4
      ⟨4723, 4787, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_34 :
    pcp086_odBoxOk 4
      ⟨4787, 4851, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_35 :
    pcp086_odBoxOk 4
      ⟨4851, 4915, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_36 :
    pcp086_odBoxOk 4
      ⟨4915, 4979, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_37 :
    pcp086_odBoxOk 4
      ⟨4979, 5043, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_38 :
    pcp086_odBoxOk 4
      ⟨5043, 5107, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_39 :
    pcp086_odBoxOk 4
      ⟨5107, 5171, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_40 :
    pcp086_odBoxOk 4
      ⟨5171, 5235, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_41 :
    pcp086_odBoxOk 4
      ⟨5235, 5299, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_42 :
    pcp086_odBoxOk 4
      ⟨5299, 5363, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_43 :
    pcp086_odBoxOk 4
      ⟨5363, 5427, 512, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_44 :
    pcp086_odBoxOk 4
      ⟨5427, 5555, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_45 :
    pcp086_odBoxOk 4
      ⟨5555, 5683, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_46 :
    pcp086_odBoxOk 4
      ⟨5683, 5811, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_47 :
    pcp086_odBoxOk 4
      ⟨5811, 5939, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_48 :
    pcp086_odBoxOk 4
      ⟨5939, 6067, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_49 :
    pcp086_odBoxOk 4
      ⟨6067, 6195, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_50 :
    pcp086_odBoxOk 4
      ⟨6195, 6323, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_51 :
    pcp086_odBoxOk 4
      ⟨6323, 6451, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_52 :
    pcp086_odBoxOk 4
      ⟨6451, 6579, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_53 :
    pcp086_odBoxOk 4
      ⟨6579, 6707, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_54 :
    pcp086_odBoxOk 4
      ⟨6707, 6835, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_55 :
    pcp086_odBoxOk 4
      ⟨6835, 6963, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_56 :
    pcp086_odBoxOk 4
      ⟨6963, 7091, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_57 :
    pcp086_odBoxOk 4
      ⟨7091, 7219, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_58 :
    pcp086_odBoxOk 4
      ⟨7219, 7347, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_59 :
    pcp086_odBoxOk 4
      ⟨7347, 7475, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_60 :
    pcp086_odBoxOk 4
      ⟨7475, 7603, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_61 :
    pcp086_odBoxOk 4
      ⟨7603, 7859, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_62 :
    pcp086_odBoxOk 4
      ⟨7859, 8115, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_63 :
    pcp086_odBoxOk 4
      ⟨8115, 8371, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_64 :
    pcp086_odBoxOk 4
      ⟨8371, 8627, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_65 :
    pcp086_odBoxOk 4
      ⟨8627, 8883, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_66 :
    pcp086_odBoxOk 4
      ⟨8883, 9139, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_67 :
    pcp086_odBoxOk 4
      ⟨9139, 9395, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_68 :
    pcp086_odBoxOk 4
      ⟨9395, 9651, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_69 :
    pcp086_odBoxOk 4
      ⟨9651, 9907, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_70 :
    pcp086_odBoxOk 4
      ⟨9907, 10163, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_71 :
    pcp086_odBoxOk 4
      ⟨10163, 10419, 512, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_72 :
    pcp086_odBoxOk 4
      ⟨10419, 10675, 512, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_73 :
    pcp086_odBoxOk 4
      ⟨10675, 10931, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_74 :
    pcp086_odBoxOk 4
      ⟨10931, 11443, 512, 27, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_75 :
    pcp086_odBoxOk 4
      ⟨11443, 11955, 512, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_76 :
    pcp086_odBoxOk 4
      ⟨11955, 12467, 512, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_77 :
    pcp086_odBoxOk 4
      ⟨12467, 12979, 512, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_78 :
    pcp086_odBoxOk 4
      ⟨12979, 13491, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_79 :
    pcp086_odBoxOk 4
      ⟨13491, 14003, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_80 :
    pcp086_odBoxOk 4
      ⟨14003, 14515, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_81 :
    pcp086_odBoxOk 4
      ⟨14515, 15027, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_82 :
    pcp086_odBoxOk 4
      ⟨15027, 15539, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_83 :
    pcp086_odBoxOk 4
      ⟨15539, 16051, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_84 :
    pcp086_odBoxOk 4
      ⟨16051, 16563, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_85 :
    pcp086_odBoxOk 4
      ⟨16563, 17075, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_86 :
    pcp086_odBoxOk 4
      ⟨17075, 18099, 512, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_87 :
    pcp086_odBoxOk 4
      ⟨18099, 19123, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_88 :
    pcp086_odBoxOk 4
      ⟨19123, 20147, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_89 :
    pcp086_odBoxOk 4
      ⟨20147, 21171, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_90 :
    pcp086_odBoxOk 4
      ⟨21171, 22195, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_91 :
    pcp086_odBoxOk 4
      ⟨22195, 23219, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp086_od4_s1_92 :
    pcp086_odBoxOk 4
      ⟨23219, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp086_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨3189, 3191, 512, 48, 11, 1, false⟩, ⟨3191, 3195, 512, 42, 11, 1, false⟩,
   ⟨3195, 3203, 512, 42, 11, 1, false⟩, ⟨3203, 3219, 512, 42, 11, 1, false⟩,
   ⟨3219, 3235, 512, 42, 10, 1, false⟩, ⟨3235, 3251, 512, 42, 10, 1, false⟩,
   ⟨3251, 3283, 512, 42, 11, 1, false⟩, ⟨3283, 3315, 512, 42, 10, 1, false⟩,
   ⟨3315, 3347, 512, 42, 9, 1, false⟩, ⟨3347, 3379, 512, 42, 9, 1, false⟩,
   ⟨3379, 3411, 512, 42, 8, 1, false⟩, ⟨3411, 3443, 512, 42, 8, 1, false⟩,
   ⟨3443, 3475, 512, 42, 8, 1, false⟩, ⟨3475, 3507, 512, 42, 7, 1, false⟩,
   ⟨3507, 3571, 512, 42, 10, 1, false⟩, ⟨3571, 3635, 512, 42, 9, 1, false⟩,
   ⟨3635, 3699, 512, 41, 8, 1, false⟩, ⟨3699, 3763, 512, 41, 8, 1, false⟩,
   ⟨3763, 3827, 512, 41, 7, 1, false⟩, ⟨3827, 3891, 512, 41, 7, 1, false⟩,
   ⟨3891, 3955, 512, 41, 7, 1, false⟩, ⟨3955, 4019, 512, 41, 7, 1, false⟩,
   ⟨4019, 4083, 512, 41, 7, 1, false⟩, ⟨4083, 4147, 512, 41, 7, 1, false⟩,
   ⟨4147, 4211, 512, 40, 7, 1, false⟩, ⟨4211, 4275, 512, 40, 7, 1, false⟩,
   ⟨4275, 4339, 512, 40, 7, 1, false⟩, ⟨4339, 4403, 512, 40, 7, 1, false⟩,
   ⟨4403, 4467, 512, 40, 7, 1, false⟩, ⟨4467, 4531, 512, 40, 7, 1, false⟩,
   ⟨4531, 4595, 512, 40, 7, 1, false⟩, ⟨4595, 4659, 512, 40, 6, 1, false⟩,
   ⟨4659, 4723, 512, 39, 6, 1, false⟩, ⟨4723, 4787, 512, 39, 6, 1, false⟩,
   ⟨4787, 4851, 512, 39, 6, 1, false⟩, ⟨4851, 4915, 512, 39, 6, 1, false⟩,
   ⟨4915, 4979, 512, 39, 6, 1, false⟩, ⟨4979, 5043, 512, 39, 6, 1, false⟩,
   ⟨5043, 5107, 512, 39, 6, 1, false⟩, ⟨5107, 5171, 512, 39, 6, 1, false⟩,
   ⟨5171, 5235, 512, 38, 6, 1, false⟩, ⟨5235, 5299, 512, 38, 6, 1, false⟩,
   ⟨5299, 5363, 512, 38, 6, 1, false⟩, ⟨5363, 5427, 512, 38, 5, 1, false⟩,
   ⟨5427, 5555, 512, 38, 9, 1, false⟩, ⟨5555, 5683, 512, 38, 8, 1, false⟩,
   ⟨5683, 5811, 512, 37, 7, 1, false⟩, ⟨5811, 5939, 512, 37, 7, 1, false⟩,
   ⟨5939, 6067, 512, 37, 7, 1, false⟩, ⟨6067, 6195, 512, 37, 7, 1, false⟩,
   ⟨6195, 6323, 512, 36, 6, 1, false⟩, ⟨6323, 6451, 512, 36, 6, 1, false⟩,
   ⟨6451, 6579, 512, 36, 6, 1, false⟩, ⟨6579, 6707, 512, 36, 5, 1, false⟩,
   ⟨6707, 6835, 512, 35, 5, 1, false⟩, ⟨6835, 6963, 512, 35, 5, 1, false⟩,
   ⟨6963, 7091, 512, 35, 5, 1, false⟩, ⟨7091, 7219, 512, 35, 5, 1, false⟩,
   ⟨7219, 7347, 512, 34, 5, 1, false⟩, ⟨7347, 7475, 512, 34, 5, 1, false⟩]
def pcp086_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨7475, 7603, 512, 34, 5, 1, false⟩, ⟨7603, 7859, 512, 34, 8, 1, false⟩,
   ⟨7859, 8115, 512, 33, 6, 1, false⟩, ⟨8115, 8371, 512, 33, 6, 1, false⟩,
   ⟨8371, 8627, 512, 32, 5, 1, false⟩, ⟨8627, 8883, 512, 32, 5, 1, false⟩,
   ⟨8883, 9139, 512, 31, 5, 1, false⟩, ⟨9139, 9395, 512, 31, 5, 1, false⟩,
   ⟨9395, 9651, 512, 30, 5, 1, false⟩, ⟨9651, 9907, 512, 30, 5, 1, false⟩,
   ⟨9907, 10163, 512, 29, 5, 1, false⟩, ⟨10163, 10419, 512, 29, 4, 1, false⟩,
   ⟨10419, 10675, 512, 28, 4, 1, false⟩, ⟨10675, 10931, 512, 28, 6, 0, false⟩,
   ⟨10931, 11443, 512, 27, 7, 1, false⟩, ⟨11443, 11955, 512, 26, 6, 1, false⟩,
   ⟨11955, 12467, 512, 25, 5, 1, false⟩, ⟨12467, 12979, 512, 24, 6, 0, false⟩,
   ⟨12979, 13491, 512, 23, 5, 0, false⟩, ⟨13491, 14003, 512, 22, 5, 0, false⟩,
   ⟨14003, 14515, 512, 21, 5, 0, false⟩, ⟨14515, 15027, 512, 20, 5, 0, false⟩,
   ⟨15027, 15539, 512, 19, 4, 0, false⟩, ⟨15539, 16051, 512, 18, 4, 0, false⟩,
   ⟨16051, 16563, 512, 17, 4, 0, false⟩, ⟨16563, 17075, 512, 16, 4, 0, false⟩,
   ⟨17075, 18099, 512, 15, 7, 1, false⟩, ⟨18099, 19123, 512, 13, 6, 0, false⟩,
   ⟨19123, 20147, 512, 11, 5, 0, false⟩, ⟨20147, 21171, 512, 9, 5, 0, false⟩,
   ⟨21171, 22195, 512, 7, 5, 0, false⟩, ⟨22195, 23219, 512, 5, 4, 0, false⟩,
   ⟨23219, 24576, 512, 3, 3, 0, false⟩]
def pcp086_od4_s1_boxes : List OddFastBox :=
  pcp086_od4_s1_boxes_c0 ++ pcp086_od4_s1_boxes_c1
private theorem pcp086_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 4 48 1 24576 512
      7475 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 4 48 1 24576 512
      3189 512 (pcp086_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_59 <|
  hr
private theorem pcp086_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 4 48 1 24576 512
      7475 512 pcp086_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp086_od4_s1_92 <|
  checkOddSegFast_nil (by decide)
theorem pcp086_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp086_pPos pcp086_pNeg pcp086_pPosCol pcp086_pNegCol
      1024 1027 2610 2630 2000 4 48 1 24576 512
      3189 512 pcp086_od4_s1_boxes = true :=
  pcp086_od4_s1_ok_s0 <|
  pcp086_od4_s1_ok_last

theorem pcp086_od4_s1 :
    OnRect 1024 1027 2610 2630 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp086_alpha 48 1 4
        3189 512 24576 512) :=
  pcp086_oddSeg 4 3189 512 (by decide) 24576 512 (by decide)
    pcp086_od4_s1_boxes rfl pcp086_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
