/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP022Core

/-!
# Parent Odd Continuum Chunk 7 for `[517/1000,324/625]x[11/8,2767/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp022_od7_s0_0 :
    pcp022_odBoxOk 7
      ⟨128, 129, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_1 :
    pcp022_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_2 :
    pcp022_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_3 :
    pcp022_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_4 :
    pcp022_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_5 :
    pcp022_odBoxOk 7
      ⟨133, 134, 16, 40, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_6 :
    pcp022_odBoxOk 7
      ⟨268, 269, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_7 :
    pcp022_odBoxOk 7
      ⟨269, 270, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_8 :
    pcp022_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_9 :
    pcp022_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_10 :
    pcp022_odBoxOk 7
      ⟨272, 273, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_11 :
    pcp022_odBoxOk 7
      ⟨273, 274, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_12 :
    pcp022_odBoxOk 7
      ⟨548, 549, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_13 :
    pcp022_odBoxOk 7
      ⟨549, 550, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_14 :
    pcp022_odBoxOk 7
      ⟨550, 551, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_15 :
    pcp022_odBoxOk 7
      ⟨551, 552, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_16 :
    pcp022_odBoxOk 7
      ⟨1104, 1105, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_17 :
    pcp022_odBoxOk 7
      ⟨1105, 1106, 128, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_18 :
    pcp022_odBoxOk 7
      ⟨2212, 2213, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_19 :
    pcp022_odBoxOk 7
      ⟨4426, 4427, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_20 :
    pcp022_odBoxOk 7
      ⟨8854, 8855, 1024, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s0_21 :
    pcp022_odBoxOk 7
      ⟨8855, 8856, 1024, 46, 19, 2, false⟩ = true := by
  decide +kernel
def pcp022_od7_s0_boxes : List OddFastBox :=
  [⟨128, 129, 16, 40, 9, 1, true⟩, ⟨129, 130, 16, 40, 9, 1, true⟩,
   ⟨130, 131, 16, 40, 10, 1, true⟩, ⟨131, 132, 16, 40, 10, 1, true⟩,
   ⟨132, 133, 16, 40, 11, 1, true⟩, ⟨133, 134, 16, 40, 14, 1, true⟩,
   ⟨268, 269, 32, 40, 10, 1, true⟩, ⟨269, 270, 32, 40, 10, 1, true⟩,
   ⟨270, 271, 32, 40, 10, 1, true⟩, ⟨271, 272, 32, 40, 10, 1, true⟩,
   ⟨272, 273, 32, 40, 12, 1, false⟩, ⟨273, 274, 32, 40, 12, 1, false⟩,
   ⟨548, 549, 64, 40, 11, 1, false⟩, ⟨549, 550, 64, 40, 11, 1, false⟩,
   ⟨550, 551, 64, 40, 12, 1, false⟩, ⟨551, 552, 64, 40, 12, 1, false⟩,
   ⟨1104, 1105, 128, 40, 12, 1, false⟩, ⟨1105, 1106, 128, 40, 13, 1, false⟩,
   ⟨2212, 2213, 256, 46, 14, 1, false⟩, ⟨4426, 4427, 512, 46, 14, 1, false⟩,
   ⟨8854, 8855, 1024, 46, 15, 1, false⟩, ⟨8855, 8856, 1024, 46, 19, 2, false⟩]
theorem pcp022_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 7 48 1 8856 1024 128 16 pcp022_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s0_21 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od7_s0 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 7
        128 16 8856 1024) :=
  pcp022_oddSeg 7 128 16 (by decide) 8856 1024 (by decide)
    pcp022_od7_s0_boxes rfl pcp022_od7_s0_ok

theorem pcp022_od7_s1_0 :
    pcp022_odBoxOk 7
      ⟨4580, 4581, 512, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_1 :
    pcp022_odBoxOk 7
      ⟨4581, 4583, 512, 46, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_2 :
    pcp022_odBoxOk 7
      ⟨4583, 4587, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_3 :
    pcp022_odBoxOk 7
      ⟨4587, 4595, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_4 :
    pcp022_odBoxOk 7
      ⟨4595, 4603, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_5 :
    pcp022_odBoxOk 7
      ⟨4603, 4619, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_6 :
    pcp022_odBoxOk 7
      ⟨4619, 4635, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_7 :
    pcp022_odBoxOk 7
      ⟨4635, 4651, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_8 :
    pcp022_odBoxOk 7
      ⟨4651, 4667, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_9 :
    pcp022_odBoxOk 7
      ⟨4667, 4683, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_10 :
    pcp022_odBoxOk 7
      ⟨4683, 4715, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_11 :
    pcp022_odBoxOk 7
      ⟨4715, 4747, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_12 :
    pcp022_odBoxOk 7
      ⟨4747, 4779, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_13 :
    pcp022_odBoxOk 7
      ⟨4779, 4811, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_14 :
    pcp022_odBoxOk 7
      ⟨4811, 4843, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_15 :
    pcp022_odBoxOk 7
      ⟨4843, 4875, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_16 :
    pcp022_odBoxOk 7
      ⟨4875, 4907, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_17 :
    pcp022_odBoxOk 7
      ⟨4907, 4971, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_18 :
    pcp022_odBoxOk 7
      ⟨4971, 5035, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_19 :
    pcp022_odBoxOk 7
      ⟨5035, 5099, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_20 :
    pcp022_odBoxOk 7
      ⟨5099, 5163, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_21 :
    pcp022_odBoxOk 7
      ⟨5163, 5227, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_22 :
    pcp022_odBoxOk 7
      ⟨5227, 5291, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_23 :
    pcp022_odBoxOk 7
      ⟨5291, 5355, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_24 :
    pcp022_odBoxOk 7
      ⟨5355, 5419, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_25 :
    pcp022_odBoxOk 7
      ⟨5419, 5483, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_26 :
    pcp022_odBoxOk 7
      ⟨5483, 5611, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_27 :
    pcp022_odBoxOk 7
      ⟨5611, 5739, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_28 :
    pcp022_odBoxOk 7
      ⟨5739, 5867, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_29 :
    pcp022_odBoxOk 7
      ⟨5867, 5995, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_30 :
    pcp022_odBoxOk 7
      ⟨5995, 6123, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_31 :
    pcp022_odBoxOk 7
      ⟨6123, 6251, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_32 :
    pcp022_odBoxOk 7
      ⟨6251, 6379, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_33 :
    pcp022_odBoxOk 7
      ⟨6379, 6507, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_34 :
    pcp022_odBoxOk 7
      ⟨6507, 6635, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_35 :
    pcp022_odBoxOk 7
      ⟨6635, 6763, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_36 :
    pcp022_odBoxOk 7
      ⟨6763, 6891, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_37 :
    pcp022_odBoxOk 7
      ⟨6891, 7147, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_38 :
    pcp022_odBoxOk 7
      ⟨7147, 7403, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_39 :
    pcp022_odBoxOk 7
      ⟨7403, 7659, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_40 :
    pcp022_odBoxOk 7
      ⟨7659, 7915, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_41 :
    pcp022_odBoxOk 7
      ⟨7915, 8171, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_42 :
    pcp022_odBoxOk 7
      ⟨8171, 8427, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_43 :
    pcp022_odBoxOk 7
      ⟨8427, 8683, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_44 :
    pcp022_odBoxOk 7
      ⟨8683, 8939, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_45 :
    pcp022_odBoxOk 7
      ⟨8939, 9195, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_46 :
    pcp022_odBoxOk 7
      ⟨9195, 9451, 512, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_47 :
    pcp022_odBoxOk 7
      ⟨9451, 9963, 512, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_48 :
    pcp022_odBoxOk 7
      ⟨9963, 10475, 512, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_49 :
    pcp022_odBoxOk 7
      ⟨10475, 10987, 512, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_50 :
    pcp022_odBoxOk 7
      ⟨10987, 11499, 512, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_51 :
    pcp022_odBoxOk 7
      ⟨11499, 12011, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_52 :
    pcp022_odBoxOk 7
      ⟨12011, 12523, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_53 :
    pcp022_odBoxOk 7
      ⟨12523, 13035, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_54 :
    pcp022_odBoxOk 7
      ⟨13035, 13547, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_55 :
    pcp022_odBoxOk 7
      ⟨13547, 14571, 512, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_56 :
    pcp022_odBoxOk 7
      ⟨14571, 15595, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_57 :
    pcp022_odBoxOk 7
      ⟨15595, 16619, 512, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_58 :
    pcp022_odBoxOk 7
      ⟨16619, 17643, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_59 :
    pcp022_odBoxOk 7
      ⟨17643, 18667, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_60 :
    pcp022_odBoxOk 7
      ⟨18667, 19691, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_61 :
    pcp022_odBoxOk 7
      ⟨19691, 20715, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_62 :
    pcp022_odBoxOk 7
      ⟨20715, 22763, 512, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp022_od7_s1_63 :
    pcp022_odBoxOk 7
      ⟨22763, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp022_od7_s1_boxes : List OddFastBox :=
  [⟨4580, 4581, 512, 46, 14, 1, false⟩, ⟨4581, 4583, 512, 46, 13, 1, false⟩,
   ⟨4583, 4587, 512, 40, 12, 1, false⟩, ⟨4587, 4595, 512, 40, 12, 1, false⟩,
   ⟨4595, 4603, 512, 40, 11, 1, false⟩, ⟨4603, 4619, 512, 40, 12, 1, false⟩,
   ⟨4619, 4635, 512, 39, 11, 1, false⟩, ⟨4635, 4651, 512, 39, 10, 1, false⟩,
   ⟨4651, 4667, 512, 39, 10, 1, false⟩, ⟨4667, 4683, 512, 39, 10, 1, false⟩,
   ⟨4683, 4715, 512, 39, 11, 1, false⟩, ⟨4715, 4747, 512, 39, 10, 1, false⟩,
   ⟨4747, 4779, 512, 39, 9, 1, false⟩, ⟨4779, 4811, 512, 39, 8, 1, false⟩,
   ⟨4811, 4843, 512, 39, 8, 1, false⟩, ⟨4843, 4875, 512, 39, 8, 1, false⟩,
   ⟨4875, 4907, 512, 39, 8, 1, false⟩, ⟨4907, 4971, 512, 39, 10, 1, false⟩,
   ⟨4971, 5035, 512, 39, 8, 1, false⟩, ⟨5035, 5099, 512, 39, 8, 1, false⟩,
   ⟨5099, 5163, 512, 39, 8, 1, false⟩, ⟨5163, 5227, 512, 38, 8, 1, false⟩,
   ⟨5227, 5291, 512, 38, 7, 1, false⟩, ⟨5291, 5355, 512, 38, 7, 1, false⟩,
   ⟨5355, 5419, 512, 38, 7, 1, false⟩, ⟨5419, 5483, 512, 38, 6, 1, false⟩,
   ⟨5483, 5611, 512, 38, 9, 1, false⟩, ⟨5611, 5739, 512, 38, 8, 1, false⟩,
   ⟨5739, 5867, 512, 37, 7, 1, false⟩, ⟨5867, 5995, 512, 37, 7, 1, false⟩,
   ⟨5995, 6123, 512, 37, 6, 1, false⟩, ⟨6123, 6251, 512, 37, 6, 1, false⟩,
   ⟨6251, 6379, 512, 36, 6, 1, false⟩, ⟨6379, 6507, 512, 36, 6, 1, false⟩,
   ⟨6507, 6635, 512, 36, 6, 1, false⟩, ⟨6635, 6763, 512, 36, 6, 1, false⟩,
   ⟨6763, 6891, 512, 35, 6, 1, false⟩, ⟨6891, 7147, 512, 35, 8, 1, false⟩,
   ⟨7147, 7403, 512, 35, 7, 1, false⟩, ⟨7403, 7659, 512, 34, 6, 1, false⟩,
   ⟨7659, 7915, 512, 34, 6, 1, false⟩, ⟨7915, 8171, 512, 33, 6, 1, false⟩,
   ⟨8171, 8427, 512, 33, 6, 1, false⟩, ⟨8427, 8683, 512, 32, 6, 1, false⟩,
   ⟨8683, 8939, 512, 32, 6, 1, false⟩, ⟨8939, 9195, 512, 31, 5, 1, false⟩,
   ⟨9195, 9451, 512, 31, 6, 0, false⟩, ⟨9451, 9963, 512, 30, 8, 1, false⟩,
   ⟨9963, 10475, 512, 29, 6, 1, false⟩, ⟨10475, 10987, 512, 28, 7, 0, false⟩,
   ⟨10987, 11499, 512, 27, 6, 0, false⟩, ⟨11499, 12011, 512, 26, 6, 0, false⟩,
   ⟨12011, 12523, 512, 25, 5, 0, false⟩, ⟨12523, 13035, 512, 24, 5, 0, false⟩,
   ⟨13035, 13547, 512, 23, 5, 0, false⟩, ⟨13547, 14571, 512, 22, 7, 0, false⟩,
   ⟨14571, 15595, 512, 20, 6, 0, false⟩, ⟨15595, 16619, 512, 18, 6, 0, false⟩,
   ⟨16619, 17643, 512, 16, 5, 0, false⟩, ⟨17643, 18667, 512, 14, 5, 0, false⟩,
   ⟨18667, 19691, 512, 12, 5, 0, false⟩, ⟨19691, 20715, 512, 10, 5, 0, false⟩,
   ⟨20715, 22763, 512, 8, 6, 0, false⟩, ⟨22763, 24576, 512, 4, 4, 0, false⟩]
theorem pcp022_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp022_pPos pcp022_pNeg pcp022_pPosCol pcp022_pNegCol
      5170 5184 13750 13835 10000 7 48 1 24576 512 4580 512 pcp022_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp022_od7_s1_63 <|
  checkOddSegFast_nil (by decide)

theorem pcp022_od7_s1 :
    OnRect 5170 5184 13750 13835 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp022_alpha 48 1 7
        4580 512 24576 512) :=
  pcp022_oddSeg 7 4580 512 (by decide) 24576 512 (by decide)
    pcp022_od7_s1_boxes rfl pcp022_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
