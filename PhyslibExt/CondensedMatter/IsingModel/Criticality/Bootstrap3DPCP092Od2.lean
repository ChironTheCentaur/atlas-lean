/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP092Core

/-!
# Parent Odd Continuum Chunk 2 for `[1027/2000,103/200]x[2733/2000,2739/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp092_od2_s0_0 :
    pcp092_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_1 :
    pcp092_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_2 :
    pcp092_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_3 :
    pcp092_odBoxOk 2
      ⟨51, 52, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_4 :
    pcp092_odBoxOk 2
      ⟨52, 53, 16, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_5 :
    pcp092_odBoxOk 2
      ⟨106, 107, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_6 :
    pcp092_odBoxOk 2
      ⟨107, 108, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_7 :
    pcp092_odBoxOk 2
      ⟨108, 109, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_8 :
    pcp092_odBoxOk 2
      ⟨109, 110, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_9 :
    pcp092_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_10 :
    pcp092_odBoxOk 2
      ⟨111, 112, 32, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_11 :
    pcp092_odBoxOk 2
      ⟨224, 225, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_12 :
    pcp092_odBoxOk 2
      ⟨225, 226, 64, 45, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_13 :
    pcp092_odBoxOk 2
      ⟨452, 453, 128, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_14 :
    pcp092_odBoxOk 2
      ⟨453, 454, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_15 :
    pcp092_odBoxOk 2
      ⟨454, 455, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_16 :
    pcp092_odBoxOk 2
      ⟨455, 456, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_17 :
    pcp092_odBoxOk 2
      ⟨456, 457, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_18 :
    pcp092_odBoxOk 2
      ⟨457, 458, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_19 :
    pcp092_odBoxOk 2
      ⟨916, 917, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_20 :
    pcp092_odBoxOk 2
      ⟨917, 918, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_21 :
    pcp092_odBoxOk 2
      ⟨918, 919, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_22 :
    pcp092_odBoxOk 2
      ⟨1838, 1839, 512, 51, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s0_23 :
    pcp092_odBoxOk 2
      ⟨3678, 3679, 1024, 51, 18, 2, false⟩ = true := by
  decide +kernel
def pcp092_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩,
   ⟨51, 52, 16, 45, 12, 1, true⟩, ⟨52, 53, 16, 45, 14, 1, true⟩, ⟨106, 107, 32, 45, 12, 1, true⟩,
   ⟨107, 108, 32, 45, 12, 1, true⟩, ⟨108, 109, 32, 45, 13, 1, true⟩,
   ⟨109, 110, 32, 45, 13, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨111, 112, 32, 45, 15, 1, true⟩, ⟨224, 225, 64, 45, 15, 1, false⟩,
   ⟨225, 226, 64, 45, 16, 1, false⟩, ⟨452, 453, 128, 45, 13, 1, false⟩,
   ⟨453, 454, 128, 45, 14, 1, false⟩, ⟨454, 455, 128, 45, 14, 1, false⟩,
   ⟨455, 456, 128, 45, 14, 1, false⟩, ⟨456, 457, 128, 45, 15, 1, false⟩,
   ⟨457, 458, 128, 45, 15, 1, false⟩, ⟨916, 917, 256, 51, 15, 1, false⟩,
   ⟨917, 918, 256, 51, 15, 1, false⟩, ⟨918, 919, 256, 51, 17, 1, false⟩,
   ⟨1838, 1839, 512, 51, 17, 1, false⟩, ⟨3678, 3679, 1024, 51, 18, 2, false⟩]
theorem pcp092_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 2 48 1 3679 1024 48 16 pcp092_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp092_od2_s0 :
    OnRect 1027 1030 2733 2739 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp092_alpha 48 1 2
        48 16 3679 1024) :=
  pcp092_oddSeg 2 48 16 (by decide) 3679 1024 (by decide)
    pcp092_od2_s0_boxes rfl pcp092_od2_s0_ok

theorem pcp092_od2_s1_0 :
    pcp092_odBoxOk 2
      ⟨4639, 4641, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_1 :
    pcp092_odBoxOk 2
      ⟨4641, 4645, 1024, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_2 :
    pcp092_odBoxOk 2
      ⟨4645, 4653, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_3 :
    pcp092_odBoxOk 2
      ⟨4653, 4661, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_4 :
    pcp092_odBoxOk 2
      ⟨4661, 4669, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_5 :
    pcp092_odBoxOk 2
      ⟨4669, 4677, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_6 :
    pcp092_odBoxOk 2
      ⟨4677, 4685, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_7 :
    pcp092_odBoxOk 2
      ⟨4685, 4701, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_8 :
    pcp092_odBoxOk 2
      ⟨4701, 4717, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_9 :
    pcp092_odBoxOk 2
      ⟨4717, 4733, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_10 :
    pcp092_odBoxOk 2
      ⟨4733, 4749, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_11 :
    pcp092_odBoxOk 2
      ⟨4749, 4765, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_12 :
    pcp092_odBoxOk 2
      ⟨4765, 4781, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_13 :
    pcp092_odBoxOk 2
      ⟨4781, 4797, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_14 :
    pcp092_odBoxOk 2
      ⟨4797, 4813, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_15 :
    pcp092_odBoxOk 2
      ⟨4813, 4829, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_16 :
    pcp092_odBoxOk 2
      ⟨4829, 4845, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_17 :
    pcp092_odBoxOk 2
      ⟨4845, 4861, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_18 :
    pcp092_odBoxOk 2
      ⟨4861, 4877, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_19 :
    pcp092_odBoxOk 2
      ⟨4877, 4893, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_20 :
    pcp092_odBoxOk 2
      ⟨4893, 4925, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_21 :
    pcp092_odBoxOk 2
      ⟨4925, 4957, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_22 :
    pcp092_odBoxOk 2
      ⟨4957, 4989, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_23 :
    pcp092_odBoxOk 2
      ⟨4989, 5021, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_24 :
    pcp092_odBoxOk 2
      ⟨5021, 5053, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_25 :
    pcp092_odBoxOk 2
      ⟨5053, 5085, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_26 :
    pcp092_odBoxOk 2
      ⟨5085, 5117, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_27 :
    pcp092_odBoxOk 2
      ⟨5117, 5149, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_28 :
    pcp092_odBoxOk 2
      ⟨5149, 5181, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_29 :
    pcp092_odBoxOk 2
      ⟨5181, 5213, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_30 :
    pcp092_odBoxOk 2
      ⟨5213, 5245, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_31 :
    pcp092_odBoxOk 2
      ⟨5245, 5277, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_32 :
    pcp092_odBoxOk 2
      ⟨5277, 5309, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_33 :
    pcp092_odBoxOk 2
      ⟨5309, 5341, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_34 :
    pcp092_odBoxOk 2
      ⟨5341, 5373, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_35 :
    pcp092_odBoxOk 2
      ⟨5373, 5405, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_36 :
    pcp092_odBoxOk 2
      ⟨5405, 5437, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_37 :
    pcp092_odBoxOk 2
      ⟨5437, 5469, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_38 :
    pcp092_odBoxOk 2
      ⟨5469, 5501, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_39 :
    pcp092_odBoxOk 2
      ⟨5501, 5533, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_40 :
    pcp092_odBoxOk 2
      ⟨5533, 5565, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_41 :
    pcp092_odBoxOk 2
      ⟨5565, 5597, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_42 :
    pcp092_odBoxOk 2
      ⟨5597, 5629, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_43 :
    pcp092_odBoxOk 2
      ⟨5629, 5661, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_44 :
    pcp092_odBoxOk 2
      ⟨5661, 5693, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_45 :
    pcp092_odBoxOk 2
      ⟨5693, 5725, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_46 :
    pcp092_odBoxOk 2
      ⟨5725, 5757, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_47 :
    pcp092_odBoxOk 2
      ⟨5757, 5789, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_48 :
    pcp092_odBoxOk 2
      ⟨5789, 5821, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_49 :
    pcp092_odBoxOk 2
      ⟨5821, 5853, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_50 :
    pcp092_odBoxOk 2
      ⟨5853, 5885, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_51 :
    pcp092_odBoxOk 2
      ⟨5885, 5917, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_52 :
    pcp092_odBoxOk 2
      ⟨5917, 5949, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_53 :
    pcp092_odBoxOk 2
      ⟨5949, 5981, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_54 :
    pcp092_odBoxOk 2
      ⟨5981, 6013, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_55 :
    pcp092_odBoxOk 2
      ⟨6013, 6045, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_56 :
    pcp092_odBoxOk 2
      ⟨6045, 6077, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_57 :
    pcp092_odBoxOk 2
      ⟨6077, 6109, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_58 :
    pcp092_odBoxOk 2
      ⟨6109, 6141, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_59 :
    pcp092_odBoxOk 2
      ⟨6141, 6173, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_60 :
    pcp092_odBoxOk 2
      ⟨6173, 6205, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_61 :
    pcp092_odBoxOk 2
      ⟨6205, 6237, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_62 :
    pcp092_odBoxOk 2
      ⟨6237, 6269, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_63 :
    pcp092_odBoxOk 2
      ⟨6269, 6301, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_64 :
    pcp092_odBoxOk 2
      ⟨6301, 6333, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_65 :
    pcp092_odBoxOk 2
      ⟨6333, 6365, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_66 :
    pcp092_odBoxOk 2
      ⟨6365, 6397, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_67 :
    pcp092_odBoxOk 2
      ⟨6397, 6429, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_68 :
    pcp092_odBoxOk 2
      ⟨6429, 6461, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_69 :
    pcp092_odBoxOk 2
      ⟨6461, 6493, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_70 :
    pcp092_odBoxOk 2
      ⟨6493, 6525, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_71 :
    pcp092_odBoxOk 2
      ⟨6525, 6557, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_72 :
    pcp092_odBoxOk 2
      ⟨6557, 6589, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_73 :
    pcp092_odBoxOk 2
      ⟨6589, 6621, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_74 :
    pcp092_odBoxOk 2
      ⟨6621, 6653, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_75 :
    pcp092_odBoxOk 2
      ⟨6653, 6685, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_76 :
    pcp092_odBoxOk 2
      ⟨6685, 6717, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_77 :
    pcp092_odBoxOk 2
      ⟨6717, 6749, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_78 :
    pcp092_odBoxOk 2
      ⟨6749, 6781, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_79 :
    pcp092_odBoxOk 2
      ⟨6781, 6813, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_80 :
    pcp092_odBoxOk 2
      ⟨6813, 6845, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_81 :
    pcp092_odBoxOk 2
      ⟨6845, 6877, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_82 :
    pcp092_odBoxOk 2
      ⟨6877, 6909, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_83 :
    pcp092_odBoxOk 2
      ⟨6909, 6941, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_84 :
    pcp092_odBoxOk 2
      ⟨6941, 6973, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_85 :
    pcp092_odBoxOk 2
      ⟨6973, 7005, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_86 :
    pcp092_odBoxOk 2
      ⟨7005, 7037, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_87 :
    pcp092_odBoxOk 2
      ⟨7037, 7069, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_88 :
    pcp092_odBoxOk 2
      ⟨7069, 7101, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_89 :
    pcp092_odBoxOk 2
      ⟨7101, 7133, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_90 :
    pcp092_odBoxOk 2
      ⟨7133, 7165, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_91 :
    pcp092_odBoxOk 2
      ⟨7165, 7197, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_92 :
    pcp092_odBoxOk 2
      ⟨7197, 7229, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_93 :
    pcp092_odBoxOk 2
      ⟨7229, 7261, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_94 :
    pcp092_odBoxOk 2
      ⟨7261, 7293, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_95 :
    pcp092_odBoxOk 2
      ⟨7293, 7325, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_96 :
    pcp092_odBoxOk 2
      ⟨7325, 7357, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_97 :
    pcp092_odBoxOk 2
      ⟨7357, 7389, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_98 :
    pcp092_odBoxOk 2
      ⟨7389, 7421, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_99 :
    pcp092_odBoxOk 2
      ⟨7421, 7453, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_100 :
    pcp092_odBoxOk 2
      ⟨7453, 7485, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_101 :
    pcp092_odBoxOk 2
      ⟨7485, 7517, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_102 :
    pcp092_odBoxOk 2
      ⟨7517, 7549, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_103 :
    pcp092_odBoxOk 2
      ⟨7549, 7613, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_104 :
    pcp092_odBoxOk 2
      ⟨7613, 7677, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_105 :
    pcp092_odBoxOk 2
      ⟨7677, 7741, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_106 :
    pcp092_odBoxOk 2
      ⟨7741, 7805, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_107 :
    pcp092_odBoxOk 2
      ⟨7805, 7869, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_108 :
    pcp092_odBoxOk 2
      ⟨7869, 7933, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_109 :
    pcp092_odBoxOk 2
      ⟨7933, 7997, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_110 :
    pcp092_odBoxOk 2
      ⟨7997, 8061, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_111 :
    pcp092_odBoxOk 2
      ⟨8061, 8125, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_112 :
    pcp092_odBoxOk 2
      ⟨8125, 8189, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_113 :
    pcp092_odBoxOk 2
      ⟨8189, 8253, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_114 :
    pcp092_odBoxOk 2
      ⟨8253, 8317, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_115 :
    pcp092_odBoxOk 2
      ⟨8317, 8381, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_116 :
    pcp092_odBoxOk 2
      ⟨8381, 8445, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_117 :
    pcp092_odBoxOk 2
      ⟨8445, 8573, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_118 :
    pcp092_odBoxOk 2
      ⟨8573, 8701, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_119 :
    pcp092_odBoxOk 2
      ⟨8701, 8829, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_120 :
    pcp092_odBoxOk 2
      ⟨8829, 8957, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_121 :
    pcp092_odBoxOk 2
      ⟨8957, 9085, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_122 :
    pcp092_odBoxOk 2
      ⟨9085, 9213, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_123 :
    pcp092_odBoxOk 2
      ⟨9213, 9341, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_124 :
    pcp092_odBoxOk 2
      ⟨9341, 9469, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_125 :
    pcp092_odBoxOk 2
      ⟨9469, 9597, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_126 :
    pcp092_odBoxOk 2
      ⟨9597, 9725, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_127 :
    pcp092_odBoxOk 2
      ⟨9725, 9853, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_128 :
    pcp092_odBoxOk 2
      ⟨9853, 9981, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_129 :
    pcp092_odBoxOk 2
      ⟨9981, 10109, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_130 :
    pcp092_odBoxOk 2
      ⟨10109, 10365, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_131 :
    pcp092_odBoxOk 2
      ⟨10365, 10621, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_132 :
    pcp092_odBoxOk 2
      ⟨10621, 10877, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_133 :
    pcp092_odBoxOk 2
      ⟨10877, 11133, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_134 :
    pcp092_odBoxOk 2
      ⟨11133, 11389, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_135 :
    pcp092_odBoxOk 2
      ⟨11389, 11645, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_136 :
    pcp092_odBoxOk 2
      ⟨11645, 11901, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_137 :
    pcp092_odBoxOk 2
      ⟨11901, 12157, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_138 :
    pcp092_odBoxOk 2
      ⟨12157, 12413, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_139 :
    pcp092_odBoxOk 2
      ⟨12413, 12669, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_140 :
    pcp092_odBoxOk 2
      ⟨12669, 12925, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_141 :
    pcp092_odBoxOk 2
      ⟨12925, 13181, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_142 :
    pcp092_odBoxOk 2
      ⟨13181, 13693, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_143 :
    pcp092_odBoxOk 2
      ⟨13693, 14205, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_144 :
    pcp092_odBoxOk 2
      ⟨14205, 14717, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_145 :
    pcp092_odBoxOk 2
      ⟨14717, 15229, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_146 :
    pcp092_odBoxOk 2
      ⟨15229, 15741, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_147 :
    pcp092_odBoxOk 2
      ⟨15741, 16253, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_148 :
    pcp092_odBoxOk 2
      ⟨16253, 16765, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_149 :
    pcp092_odBoxOk 2
      ⟨16765, 17277, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_150 :
    pcp092_odBoxOk 2
      ⟨17277, 17789, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_151 :
    pcp092_odBoxOk 2
      ⟨17789, 18301, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_152 :
    pcp092_odBoxOk 2
      ⟨18301, 18813, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_153 :
    pcp092_odBoxOk 2
      ⟨18813, 19837, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_154 :
    pcp092_odBoxOk 2
      ⟨19837, 20861, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_155 :
    pcp092_odBoxOk 2
      ⟨20861, 21885, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_156 :
    pcp092_odBoxOk 2
      ⟨21885, 22909, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_157 :
    pcp092_odBoxOk 2
      ⟨22909, 23933, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_158 :
    pcp092_odBoxOk 2
      ⟨23933, 24957, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_159 :
    pcp092_odBoxOk 2
      ⟨24957, 25981, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_160 :
    pcp092_odBoxOk 2
      ⟨25981, 27005, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_161 :
    pcp092_odBoxOk 2
      ⟨27005, 28029, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_162 :
    pcp092_odBoxOk 2
      ⟨28029, 29053, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_163 :
    pcp092_odBoxOk 2
      ⟨29053, 31101, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_164 :
    pcp092_odBoxOk 2
      ⟨31101, 33149, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_165 :
    pcp092_odBoxOk 2
      ⟨33149, 35197, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_166 :
    pcp092_odBoxOk 2
      ⟨35197, 37245, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_167 :
    pcp092_odBoxOk 2
      ⟨37245, 39293, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_168 :
    pcp092_odBoxOk 2
      ⟨39293, 41341, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_169 :
    pcp092_odBoxOk 2
      ⟨41341, 43389, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_170 :
    pcp092_odBoxOk 2
      ⟨43389, 45437, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp092_od2_s1_171 :
    pcp092_odBoxOk 2
      ⟨45437, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp092_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4639, 4641, 1024, 50, 16, 1, false⟩, ⟨4641, 4645, 1024, 50, 16, 1, false⟩,
   ⟨4645, 4653, 1024, 44, 16, 1, false⟩, ⟨4653, 4661, 1024, 44, 15, 1, false⟩,
   ⟨4661, 4669, 1024, 44, 15, 1, false⟩, ⟨4669, 4677, 1024, 44, 14, 1, false⟩,
   ⟨4677, 4685, 1024, 44, 14, 1, false⟩, ⟨4685, 4701, 1024, 44, 16, 1, false⟩,
   ⟨4701, 4717, 1024, 44, 15, 1, false⟩, ⟨4717, 4733, 1024, 44, 14, 1, false⟩,
   ⟨4733, 4749, 1024, 44, 13, 1, false⟩, ⟨4749, 4765, 1024, 44, 13, 1, false⟩,
   ⟨4765, 4781, 1024, 44, 13, 1, false⟩, ⟨4781, 4797, 1024, 44, 13, 1, false⟩,
   ⟨4797, 4813, 1024, 44, 13, 1, false⟩, ⟨4813, 4829, 1024, 44, 13, 1, false⟩,
   ⟨4829, 4845, 1024, 44, 13, 1, false⟩, ⟨4845, 4861, 1024, 44, 12, 1, false⟩,
   ⟨4861, 4877, 1024, 44, 12, 1, false⟩, ⟨4877, 4893, 1024, 44, 12, 1, false⟩,
   ⟨4893, 4925, 1024, 44, 15, 1, false⟩, ⟨4925, 4957, 1024, 44, 13, 1, false⟩,
   ⟨4957, 4989, 1024, 44, 13, 1, false⟩, ⟨4989, 5021, 1024, 44, 13, 1, false⟩,
   ⟨5021, 5053, 1024, 44, 12, 1, false⟩, ⟨5053, 5085, 1024, 44, 12, 1, false⟩,
   ⟨5085, 5117, 1024, 44, 12, 1, false⟩, ⟨5117, 5149, 1024, 44, 12, 1, false⟩,
   ⟨5149, 5181, 1024, 43, 12, 1, false⟩, ⟨5181, 5213, 1024, 43, 11, 1, false⟩,
   ⟨5213, 5245, 1024, 43, 11, 1, false⟩, ⟨5245, 5277, 1024, 43, 11, 1, false⟩,
   ⟨5277, 5309, 1024, 43, 11, 1, false⟩, ⟨5309, 5341, 1024, 43, 11, 1, false⟩,
   ⟨5341, 5373, 1024, 43, 11, 1, false⟩, ⟨5373, 5405, 1024, 43, 11, 1, false⟩,
   ⟨5405, 5437, 1024, 43, 11, 1, false⟩, ⟨5437, 5469, 1024, 43, 11, 1, false⟩,
   ⟨5469, 5501, 1024, 43, 11, 1, false⟩, ⟨5501, 5533, 1024, 43, 11, 1, false⟩,
   ⟨5533, 5565, 1024, 43, 11, 1, false⟩, ⟨5565, 5597, 1024, 43, 11, 1, false⟩,
   ⟨5597, 5629, 1024, 43, 11, 1, false⟩, ⟨5629, 5661, 1024, 43, 11, 1, false⟩,
   ⟨5661, 5693, 1024, 43, 11, 1, false⟩, ⟨5693, 5725, 1024, 43, 10, 1, false⟩,
   ⟨5725, 5757, 1024, 43, 10, 1, false⟩, ⟨5757, 5789, 1024, 43, 10, 1, false⟩,
   ⟨5789, 5821, 1024, 43, 10, 1, false⟩, ⟨5821, 5853, 1024, 43, 10, 1, false⟩,
   ⟨5853, 5885, 1024, 43, 10, 1, false⟩, ⟨5885, 5917, 1024, 43, 10, 1, false⟩,
   ⟨5917, 5949, 1024, 43, 10, 1, false⟩, ⟨5949, 5981, 1024, 43, 10, 1, false⟩,
   ⟨5981, 6013, 1024, 43, 10, 1, false⟩, ⟨6013, 6045, 1024, 43, 10, 1, false⟩,
   ⟨6045, 6077, 1024, 43, 10, 1, false⟩, ⟨6077, 6109, 1024, 43, 10, 1, false⟩,
   ⟨6109, 6141, 1024, 43, 10, 1, false⟩, ⟨6141, 6173, 1024, 43, 10, 1, false⟩]
def pcp092_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6173, 6205, 1024, 42, 10, 1, false⟩, ⟨6205, 6237, 1024, 42, 10, 1, false⟩,
   ⟨6237, 6269, 1024, 42, 10, 1, false⟩, ⟨6269, 6301, 1024, 42, 10, 1, false⟩,
   ⟨6301, 6333, 1024, 42, 10, 1, false⟩, ⟨6333, 6365, 1024, 42, 10, 1, false⟩,
   ⟨6365, 6397, 1024, 42, 10, 1, false⟩, ⟨6397, 6429, 1024, 42, 10, 1, false⟩,
   ⟨6429, 6461, 1024, 42, 10, 1, false⟩, ⟨6461, 6493, 1024, 42, 10, 1, false⟩,
   ⟨6493, 6525, 1024, 42, 10, 1, false⟩, ⟨6525, 6557, 1024, 42, 11, 1, false⟩,
   ⟨6557, 6589, 1024, 42, 11, 1, false⟩, ⟨6589, 6621, 1024, 42, 11, 1, false⟩,
   ⟨6621, 6653, 1024, 42, 11, 1, false⟩, ⟨6653, 6685, 1024, 42, 11, 1, false⟩,
   ⟨6685, 6717, 1024, 42, 11, 1, false⟩, ⟨6717, 6749, 1024, 42, 11, 1, false⟩,
   ⟨6749, 6781, 1024, 42, 11, 1, false⟩, ⟨6781, 6813, 1024, 42, 11, 1, false⟩,
   ⟨6813, 6845, 1024, 42, 11, 1, false⟩, ⟨6845, 6877, 1024, 42, 11, 1, false⟩,
   ⟨6877, 6909, 1024, 42, 11, 1, false⟩, ⟨6909, 6941, 1024, 42, 11, 1, false⟩,
   ⟨6941, 6973, 1024, 42, 11, 1, false⟩, ⟨6973, 7005, 1024, 42, 11, 1, false⟩,
   ⟨7005, 7037, 1024, 42, 11, 1, false⟩, ⟨7037, 7069, 1024, 42, 11, 1, false⟩,
   ⟨7069, 7101, 1024, 42, 11, 1, false⟩, ⟨7101, 7133, 1024, 42, 11, 1, false⟩,
   ⟨7133, 7165, 1024, 42, 11, 1, false⟩, ⟨7165, 7197, 1024, 42, 11, 1, false⟩,
   ⟨7197, 7229, 1024, 41, 10, 1, false⟩, ⟨7229, 7261, 1024, 41, 10, 1, false⟩,
   ⟨7261, 7293, 1024, 41, 10, 1, false⟩, ⟨7293, 7325, 1024, 41, 10, 1, false⟩,
   ⟨7325, 7357, 1024, 41, 10, 1, false⟩, ⟨7357, 7389, 1024, 41, 10, 1, false⟩,
   ⟨7389, 7421, 1024, 41, 10, 1, false⟩, ⟨7421, 7453, 1024, 41, 10, 1, false⟩,
   ⟨7453, 7485, 1024, 41, 9, 1, false⟩, ⟨7485, 7517, 1024, 41, 9, 1, false⟩,
   ⟨7517, 7549, 1024, 41, 9, 1, false⟩, ⟨7549, 7613, 1024, 41, 12, 1, false⟩,
   ⟨7613, 7677, 1024, 41, 11, 1, false⟩, ⟨7677, 7741, 1024, 41, 10, 1, false⟩,
   ⟨7741, 7805, 1024, 41, 10, 1, false⟩, ⟨7805, 7869, 1024, 41, 9, 1, false⟩,
   ⟨7869, 7933, 1024, 41, 9, 1, false⟩, ⟨7933, 7997, 1024, 41, 9, 1, false⟩,
   ⟨7997, 8061, 1024, 41, 9, 1, false⟩, ⟨8061, 8125, 1024, 41, 9, 1, false⟩,
   ⟨8125, 8189, 1024, 41, 9, 1, false⟩, ⟨8189, 8253, 1024, 41, 8, 1, false⟩,
   ⟨8253, 8317, 1024, 40, 8, 1, false⟩, ⟨8317, 8381, 1024, 40, 8, 1, false⟩,
   ⟨8381, 8445, 1024, 40, 8, 1, false⟩, ⟨8445, 8573, 1024, 40, 11, 1, false⟩,
   ⟨8573, 8701, 1024, 40, 9, 1, false⟩, ⟨8701, 8829, 1024, 40, 9, 1, false⟩]
def pcp092_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨8829, 8957, 1024, 40, 8, 1, false⟩, ⟨8957, 9085, 1024, 40, 8, 1, false⟩,
   ⟨9085, 9213, 1024, 40, 7, 1, false⟩, ⟨9213, 9341, 1024, 40, 7, 1, false⟩,
   ⟨9341, 9469, 1024, 39, 7, 1, false⟩, ⟨9469, 9597, 1024, 39, 7, 1, false⟩,
   ⟨9597, 9725, 1024, 39, 7, 1, false⟩, ⟨9725, 9853, 1024, 39, 7, 1, false⟩,
   ⟨9853, 9981, 1024, 39, 7, 1, false⟩, ⟨9981, 10109, 1024, 39, 6, 1, false⟩,
   ⟨10109, 10365, 1024, 39, 9, 1, false⟩, ⟨10365, 10621, 1024, 38, 7, 1, false⟩,
   ⟨10621, 10877, 1024, 38, 7, 1, false⟩, ⟨10877, 11133, 1024, 38, 7, 1, false⟩,
   ⟨11133, 11389, 1024, 38, 7, 1, false⟩, ⟨11389, 11645, 1024, 37, 6, 1, false⟩,
   ⟨11645, 11901, 1024, 37, 6, 1, false⟩, ⟨11901, 12157, 1024, 37, 5, 1, false⟩,
   ⟨12157, 12413, 1024, 37, 5, 1, false⟩, ⟨12413, 12669, 1024, 36, 5, 1, false⟩,
   ⟨12669, 12925, 1024, 36, 5, 1, false⟩, ⟨12925, 13181, 1024, 36, 5, 1, false⟩,
   ⟨13181, 13693, 1024, 36, 7, 1, false⟩, ⟨13693, 14205, 1024, 35, 7, 1, false⟩,
   ⟨14205, 14717, 1024, 35, 6, 1, false⟩, ⟨14717, 15229, 1024, 34, 5, 1, false⟩,
   ⟨15229, 15741, 1024, 34, 5, 1, false⟩, ⟨15741, 16253, 1024, 33, 5, 1, false⟩,
   ⟨16253, 16765, 1024, 33, 5, 1, false⟩, ⟨16765, 17277, 1024, 32, 5, 1, false⟩,
   ⟨17277, 17789, 1024, 32, 5, 1, false⟩, ⟨17789, 18301, 1024, 31, 5, 0, false⟩,
   ⟨18301, 18813, 1024, 31, 5, 0, false⟩, ⟨18813, 19837, 1024, 30, 7, 1, false⟩,
   ⟨19837, 20861, 1024, 29, 6, 1, false⟩, ⟨20861, 21885, 1024, 28, 6, 0, false⟩,
   ⟨21885, 22909, 1024, 27, 5, 0, false⟩, ⟨22909, 23933, 1024, 26, 5, 0, false⟩,
   ⟨23933, 24957, 1024, 25, 5, 0, false⟩, ⟨24957, 25981, 1024, 24, 5, 0, false⟩,
   ⟨25981, 27005, 1024, 23, 4, 0, false⟩, ⟨27005, 28029, 1024, 22, 4, 0, false⟩,
   ⟨28029, 29053, 1024, 21, 4, 0, false⟩, ⟨29053, 31101, 1024, 20, 6, 1, false⟩,
   ⟨31101, 33149, 1024, 18, 6, 0, false⟩, ⟨33149, 35197, 1024, 16, 5, 0, false⟩,
   ⟨35197, 37245, 1024, 14, 5, 0, false⟩, ⟨37245, 39293, 1024, 12, 5, 0, false⟩,
   ⟨39293, 41341, 1024, 10, 5, 0, false⟩, ⟨41341, 43389, 1024, 8, 4, 0, false⟩,
   ⟨43389, 45437, 1024, 6, 4, 0, false⟩, ⟨45437, 49152, 1024, 4, 4, 0, false⟩]
def pcp092_od2_s1_boxes : List OddFastBox :=
  pcp092_od2_s1_boxes_c0 ++ pcp092_od2_s1_boxes_c1 ++ pcp092_od2_s1_boxes_c2
private theorem pcp092_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 2 48 1 49152 1024
      6173 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 2 48 1 49152 1024
      4639 1024 (pcp092_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_59 <|
  hr
private theorem pcp092_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 2 48 1 49152 1024
      8829 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 2 48 1 49152 1024
      6173 1024 (pcp092_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_119 <|
  hr
private theorem pcp092_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 2 48 1 49152 1024
      8829 1024 pcp092_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp092_od2_s1_171 <|
  checkOddSegFast_nil (by decide)
theorem pcp092_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp092_pPos pcp092_pNeg pcp092_pPosCol pcp092_pNegCol
      1027 1030 2733 2739 2000 2 48 1 49152 1024
      4639 1024 pcp092_od2_s1_boxes = true :=
  pcp092_od2_s1_ok_s0 <|
  pcp092_od2_s1_ok_s1 <|
  pcp092_od2_s1_ok_last

theorem pcp092_od2_s1 :
    OnRect 1027 1030 2733 2739 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp092_alpha 48 1 2
        4639 1024 49152 1024) :=
  pcp092_oddSeg 2 4639 1024 (by decide) 49152 1024 (by decide)
    pcp092_od2_s1_boxes rfl pcp092_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
