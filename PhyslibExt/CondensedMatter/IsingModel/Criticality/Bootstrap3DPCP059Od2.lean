/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP059Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[651/500,2619/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp059_od2_s0_0 :
    pcp059_odBoxOk 2
      ⟨48, 49, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_1 :
    pcp059_odBoxOk 2
      ⟨49, 50, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_2 :
    pcp059_odBoxOk 2
      ⟨50, 51, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_3 :
    pcp059_odBoxOk 2
      ⟨51, 52, 16, 45, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_4 :
    pcp059_odBoxOk 2
      ⟨104, 105, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_5 :
    pcp059_odBoxOk 2
      ⟨210, 211, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_6 :
    pcp059_odBoxOk 2
      ⟨422, 423, 128, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_7 :
    pcp059_odBoxOk 2
      ⟨1692, 1693, 512, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp059_od2_s0_8 :
    pcp059_odBoxOk 2
      ⟨3386, 3387, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp059_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 10, 1, true⟩, ⟨49, 50, 16, 45, 11, 1, true⟩, ⟨50, 51, 16, 45, 12, 1, true⟩,
   ⟨51, 52, 16, 45, 15, 4, true⟩, ⟨104, 105, 32, 45, 13, 1, true⟩,
   ⟨210, 211, 64, 45, 14, 1, true⟩, ⟨422, 423, 128, 45, 14, 4, true⟩,
   ⟨1692, 1693, 512, 51, 15, 4, true⟩, ⟨3386, 3387, 1024, 51, 16, 4, true⟩]
theorem pcp059_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 2 48 1 3387 1024 48 16 pcp059_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od2_s0 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 2
        48 16 3387 1024) :=
  pcp059_oddSeg 2 48 16 (by decide) 3387 1024 (by decide)
    pcp059_od2_s0_boxes rfl pcp059_od2_s0_ok

theorem pcp059_od2_s1_0 :
    pcp059_odBoxOk 2
      ⟨3979, 3981, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_1 :
    pcp059_odBoxOk 2
      ⟨3981, 3985, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_2 :
    pcp059_odBoxOk 2
      ⟨3985, 3993, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_3 :
    pcp059_odBoxOk 2
      ⟨3993, 4009, 1024, 45, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_4 :
    pcp059_odBoxOk 2
      ⟨4009, 4025, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_5 :
    pcp059_odBoxOk 2
      ⟨4025, 4041, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_6 :
    pcp059_odBoxOk 2
      ⟨4041, 4057, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_7 :
    pcp059_odBoxOk 2
      ⟨4057, 4073, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_8 :
    pcp059_odBoxOk 2
      ⟨4073, 4089, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_9 :
    pcp059_odBoxOk 2
      ⟨4089, 4105, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_10 :
    pcp059_odBoxOk 2
      ⟨4105, 4121, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_11 :
    pcp059_odBoxOk 2
      ⟨4121, 4137, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_12 :
    pcp059_odBoxOk 2
      ⟨4137, 4153, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_13 :
    pcp059_odBoxOk 2
      ⟨4153, 4169, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_14 :
    pcp059_odBoxOk 2
      ⟨4169, 4185, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_15 :
    pcp059_odBoxOk 2
      ⟨4185, 4201, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_16 :
    pcp059_odBoxOk 2
      ⟨4201, 4217, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_17 :
    pcp059_odBoxOk 2
      ⟨4217, 4233, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_18 :
    pcp059_odBoxOk 2
      ⟨4233, 4249, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_19 :
    pcp059_odBoxOk 2
      ⟨4249, 4265, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_20 :
    pcp059_odBoxOk 2
      ⟨4265, 4281, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_21 :
    pcp059_odBoxOk 2
      ⟨4281, 4297, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_22 :
    pcp059_odBoxOk 2
      ⟨4297, 4305, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_23 :
    pcp059_odBoxOk 2
      ⟨4305, 4313, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_24 :
    pcp059_odBoxOk 2
      ⟨4313, 4317, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_25 :
    pcp059_odBoxOk 2
      ⟨4317, 4321, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_26 :
    pcp059_odBoxOk 2
      ⟨4321, 4322, 1024, 50, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s1_27 :
    pcp059_odBoxOk 2
      ⟨4322, 4323, 1024, 50, 19, 2, false⟩ = true := by
  decide +kernel
def pcp059_od2_s1_boxes : List OddFastBox :=
  [⟨3979, 3981, 1024, 51, 15, 1, false⟩, ⟨3981, 3985, 1024, 51, 15, 1, false⟩,
   ⟨3985, 3993, 1024, 45, 15, 1, false⟩, ⟨3993, 4009, 1024, 45, 15, 2, false⟩,
   ⟨4009, 4025, 1024, 45, 15, 1, false⟩, ⟨4025, 4041, 1024, 45, 14, 1, false⟩,
   ⟨4041, 4057, 1024, 45, 13, 1, false⟩, ⟨4057, 4073, 1024, 45, 13, 1, false⟩,
   ⟨4073, 4089, 1024, 45, 13, 1, false⟩, ⟨4089, 4105, 1024, 45, 13, 1, false⟩,
   ⟨4105, 4121, 1024, 44, 13, 1, false⟩, ⟨4121, 4137, 1024, 44, 13, 1, false⟩,
   ⟨4137, 4153, 1024, 44, 13, 1, false⟩, ⟨4153, 4169, 1024, 44, 13, 1, false⟩,
   ⟨4169, 4185, 1024, 44, 13, 1, false⟩, ⟨4185, 4201, 1024, 44, 13, 1, false⟩,
   ⟨4201, 4217, 1024, 44, 13, 1, false⟩, ⟨4217, 4233, 1024, 44, 13, 1, false⟩,
   ⟨4233, 4249, 1024, 44, 13, 1, false⟩, ⟨4249, 4265, 1024, 44, 13, 1, false⟩,
   ⟨4265, 4281, 1024, 44, 14, 1, false⟩, ⟨4281, 4297, 1024, 44, 15, 1, false⟩,
   ⟨4297, 4305, 1024, 44, 14, 1, false⟩, ⟨4305, 4313, 1024, 44, 15, 1, false⟩,
   ⟨4313, 4317, 1024, 50, 15, 1, false⟩, ⟨4317, 4321, 1024, 50, 17, 2, false⟩,
   ⟨4321, 4322, 1024, 50, 17, 2, false⟩, ⟨4322, 4323, 1024, 50, 19, 2, false⟩]
theorem pcp059_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 2 48 1 4323 1024 3979 1024 pcp059_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s1_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od2_s1 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 2
        3979 1024 4323 1024) :=
  pcp059_oddSeg 2 3979 1024 (by decide) 4323 1024 (by decide)
    pcp059_od2_s1_boxes rfl pcp059_od2_s1_ok

theorem pcp059_od2_s2_0 :
    pcp059_odBoxOk 2
      ⟨5027, 5029, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_1 :
    pcp059_odBoxOk 2
      ⟨5029, 5033, 1024, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_2 :
    pcp059_odBoxOk 2
      ⟨5033, 5041, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_3 :
    pcp059_odBoxOk 2
      ⟨5041, 5057, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_4 :
    pcp059_odBoxOk 2
      ⟨5057, 5089, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_5 :
    pcp059_odBoxOk 2
      ⟨5089, 5121, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_6 :
    pcp059_odBoxOk 2
      ⟨5121, 5153, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_7 :
    pcp059_odBoxOk 2
      ⟨5153, 5185, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_8 :
    pcp059_odBoxOk 2
      ⟨5185, 5249, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_9 :
    pcp059_odBoxOk 2
      ⟨5249, 5313, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_10 :
    pcp059_odBoxOk 2
      ⟨5313, 5377, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_11 :
    pcp059_odBoxOk 2
      ⟨5377, 5441, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_12 :
    pcp059_odBoxOk 2
      ⟨5441, 5505, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_13 :
    pcp059_odBoxOk 2
      ⟨5505, 5569, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_14 :
    pcp059_odBoxOk 2
      ⟨5569, 5633, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_15 :
    pcp059_odBoxOk 2
      ⟨5633, 5697, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_16 :
    pcp059_odBoxOk 2
      ⟨5697, 5825, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_17 :
    pcp059_odBoxOk 2
      ⟨5825, 5953, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_18 :
    pcp059_odBoxOk 2
      ⟨5953, 6081, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_19 :
    pcp059_odBoxOk 2
      ⟨6081, 6209, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_20 :
    pcp059_odBoxOk 2
      ⟨6209, 6337, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_21 :
    pcp059_odBoxOk 2
      ⟨6337, 6465, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_22 :
    pcp059_odBoxOk 2
      ⟨6465, 6593, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_23 :
    pcp059_odBoxOk 2
      ⟨6593, 6721, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_24 :
    pcp059_odBoxOk 2
      ⟨6721, 6849, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_25 :
    pcp059_odBoxOk 2
      ⟨6849, 6977, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_26 :
    pcp059_odBoxOk 2
      ⟨6977, 7233, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_27 :
    pcp059_odBoxOk 2
      ⟨7233, 7489, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_28 :
    pcp059_odBoxOk 2
      ⟨7489, 7745, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_29 :
    pcp059_odBoxOk 2
      ⟨7745, 8001, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_30 :
    pcp059_odBoxOk 2
      ⟨8001, 8257, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_31 :
    pcp059_odBoxOk 2
      ⟨8257, 8513, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_32 :
    pcp059_odBoxOk 2
      ⟨8513, 8769, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_33 :
    pcp059_odBoxOk 2
      ⟨8769, 9025, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_34 :
    pcp059_odBoxOk 2
      ⟨9025, 9281, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_35 :
    pcp059_odBoxOk 2
      ⟨9281, 9537, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_36 :
    pcp059_odBoxOk 2
      ⟨9537, 9793, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_37 :
    pcp059_odBoxOk 2
      ⟨9793, 10049, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_38 :
    pcp059_odBoxOk 2
      ⟨10049, 10561, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_39 :
    pcp059_odBoxOk 2
      ⟨10561, 11073, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_40 :
    pcp059_odBoxOk 2
      ⟨11073, 11585, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_41 :
    pcp059_odBoxOk 2
      ⟨11585, 12097, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_42 :
    pcp059_odBoxOk 2
      ⟨12097, 12609, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_43 :
    pcp059_odBoxOk 2
      ⟨12609, 13121, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_44 :
    pcp059_odBoxOk 2
      ⟨13121, 13633, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_45 :
    pcp059_odBoxOk 2
      ⟨13633, 14145, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_46 :
    pcp059_odBoxOk 2
      ⟨14145, 14657, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_47 :
    pcp059_odBoxOk 2
      ⟨14657, 15169, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_48 :
    pcp059_odBoxOk 2
      ⟨15169, 15681, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_49 :
    pcp059_odBoxOk 2
      ⟨15681, 16705, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_50 :
    pcp059_odBoxOk 2
      ⟨16705, 17729, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_51 :
    pcp059_odBoxOk 2
      ⟨17729, 18753, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_52 :
    pcp059_odBoxOk 2
      ⟨18753, 19777, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_53 :
    pcp059_odBoxOk 2
      ⟨19777, 20801, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_54 :
    pcp059_odBoxOk 2
      ⟨20801, 21825, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_55 :
    pcp059_odBoxOk 2
      ⟨21825, 22849, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_56 :
    pcp059_odBoxOk 2
      ⟨22849, 23873, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_57 :
    pcp059_odBoxOk 2
      ⟨23873, 25921, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_58 :
    pcp059_odBoxOk 2
      ⟨25921, 27969, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_59 :
    pcp059_odBoxOk 2
      ⟨27969, 30017, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_60 :
    pcp059_odBoxOk 2
      ⟨30017, 32065, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_61 :
    pcp059_odBoxOk 2
      ⟨32065, 34113, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_62 :
    pcp059_odBoxOk 2
      ⟨34113, 36161, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_63 :
    pcp059_odBoxOk 2
      ⟨36161, 38209, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_64 :
    pcp059_odBoxOk 2
      ⟨38209, 40257, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_65 :
    pcp059_odBoxOk 2
      ⟨40257, 44353, 1024, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_66 :
    pcp059_odBoxOk 2
      ⟨44353, 48449, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp059_od2_s2_67 :
    pcp059_odBoxOk 2
      ⟨48449, 49152, 1024, 1, 1, 0, false⟩ = true := by
  decide +kernel
def pcp059_od2_s2_boxes : List OddFastBox :=
  [⟨5027, 5029, 1024, 50, 13, 1, false⟩, ⟨5029, 5033, 1024, 50, 13, 1, false⟩,
   ⟨5033, 5041, 1024, 44, 13, 1, false⟩, ⟨5041, 5057, 1024, 44, 12, 1, false⟩,
   ⟨5057, 5089, 1024, 44, 13, 1, false⟩, ⟨5089, 5121, 1024, 44, 11, 1, false⟩,
   ⟨5121, 5153, 1024, 43, 11, 1, false⟩, ⟨5153, 5185, 1024, 43, 11, 1, false⟩,
   ⟨5185, 5249, 1024, 43, 13, 1, false⟩, ⟨5249, 5313, 1024, 43, 11, 1, false⟩,
   ⟨5313, 5377, 1024, 43, 10, 1, false⟩, ⟨5377, 5441, 1024, 43, 10, 1, false⟩,
   ⟨5441, 5505, 1024, 43, 9, 1, false⟩, ⟨5505, 5569, 1024, 43, 9, 1, false⟩,
   ⟨5569, 5633, 1024, 43, 9, 1, false⟩, ⟨5633, 5697, 1024, 43, 9, 1, false⟩,
   ⟨5697, 5825, 1024, 43, 10, 1, false⟩, ⟨5825, 5953, 1024, 43, 9, 1, false⟩,
   ⟨5953, 6081, 1024, 43, 9, 1, false⟩, ⟨6081, 6209, 1024, 43, 8, 1, false⟩,
   ⟨6209, 6337, 1024, 42, 8, 1, false⟩, ⟨6337, 6465, 1024, 42, 8, 1, false⟩,
   ⟨6465, 6593, 1024, 42, 7, 1, false⟩, ⟨6593, 6721, 1024, 42, 7, 1, false⟩,
   ⟨6721, 6849, 1024, 42, 7, 1, false⟩, ⟨6849, 6977, 1024, 42, 7, 1, false⟩,
   ⟨6977, 7233, 1024, 42, 9, 1, false⟩, ⟨7233, 7489, 1024, 41, 8, 1, false⟩,
   ⟨7489, 7745, 1024, 41, 7, 1, false⟩, ⟨7745, 8001, 1024, 41, 7, 1, false⟩,
   ⟨8001, 8257, 1024, 41, 7, 1, false⟩, ⟨8257, 8513, 1024, 40, 7, 1, false⟩,
   ⟨8513, 8769, 1024, 40, 6, 1, false⟩, ⟨8769, 9025, 1024, 40, 6, 1, false⟩,
   ⟨9025, 9281, 1024, 40, 6, 1, false⟩, ⟨9281, 9537, 1024, 39, 6, 1, false⟩,
   ⟨9537, 9793, 1024, 39, 6, 1, false⟩, ⟨9793, 10049, 1024, 39, 5, 1, false⟩,
   ⟨10049, 10561, 1024, 39, 8, 1, false⟩, ⟨10561, 11073, 1024, 38, 7, 1, false⟩,
   ⟨11073, 11585, 1024, 38, 7, 1, false⟩, ⟨11585, 12097, 1024, 37, 6, 1, false⟩,
   ⟨12097, 12609, 1024, 37, 6, 1, false⟩, ⟨12609, 13121, 1024, 36, 5, 1, false⟩,
   ⟨13121, 13633, 1024, 36, 5, 1, false⟩, ⟨13633, 14145, 1024, 35, 5, 1, false⟩,
   ⟨14145, 14657, 1024, 35, 5, 1, false⟩, ⟨14657, 15169, 1024, 34, 5, 1, false⟩,
   ⟨15169, 15681, 1024, 34, 5, 1, false⟩, ⟨15681, 16705, 1024, 33, 7, 1, false⟩,
   ⟨16705, 17729, 1024, 32, 6, 1, false⟩, ⟨17729, 18753, 1024, 31, 5, 1, false⟩,
   ⟨18753, 19777, 1024, 30, 7, 0, false⟩, ⟨19777, 20801, 1024, 29, 6, 0, false⟩,
   ⟨20801, 21825, 1024, 28, 5, 0, false⟩, ⟨21825, 22849, 1024, 27, 5, 0, false⟩,
   ⟨22849, 23873, 1024, 26, 5, 0, false⟩, ⟨23873, 25921, 1024, 25, 7, 1, false⟩,
   ⟨25921, 27969, 1024, 23, 6, 0, false⟩, ⟨27969, 30017, 1024, 21, 5, 0, false⟩,
   ⟨30017, 32065, 1024, 19, 5, 0, false⟩, ⟨32065, 34113, 1024, 17, 5, 0, false⟩,
   ⟨34113, 36161, 1024, 15, 4, 0, false⟩, ⟨36161, 38209, 1024, 13, 4, 0, false⟩,
   ⟨38209, 40257, 1024, 11, 4, 0, false⟩, ⟨40257, 44353, 1024, 9, 6, 0, false⟩,
   ⟨44353, 48449, 1024, 5, 5, 0, false⟩, ⟨48449, 49152, 1024, 1, 1, 0, false⟩]
theorem pcp059_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp059_pPos pcp059_pNeg pcp059_pPosCol pcp059_pNegCol
      5170 5184 13020 13095 10000 2 48 1 49152 1024 5027 1024 pcp059_od2_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp059_od2_s2_67 <|
  checkOddSegFast_nil (by decide)

theorem pcp059_od2_s2 :
    OnRect 5170 5184 13020 13095 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp059_alpha 48 1 2
        5027 1024 49152 1024) :=
  pcp059_oddSeg 2 5027 1024 (by decide) 49152 1024 (by decide)
    pcp059_od2_s2_boxes rfl pcp059_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
