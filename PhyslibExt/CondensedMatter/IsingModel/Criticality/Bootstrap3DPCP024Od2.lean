/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP024Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,5177/10000]x[1397/1000,699/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp024_od2_s0_0 :
    pcp024_odBoxOk 2
      ⟨24, 25, 8, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_1 :
    pcp024_odBoxOk 2
      ⟨25, 26, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_2 :
    pcp024_odBoxOk 2
      ⟨26, 27, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_3 :
    pcp024_odBoxOk 2
      ⟨54, 55, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_4 :
    pcp024_odBoxOk 2
      ⟨55, 56, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_5 :
    pcp024_odBoxOk 2
      ⟨112, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_6 :
    pcp024_odBoxOk 2
      ⟨113, 114, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_7 :
    pcp024_odBoxOk 2
      ⟨114, 115, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_8 :
    pcp024_odBoxOk 2
      ⟨115, 116, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_9 :
    pcp024_odBoxOk 2
      ⟨116, 117, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_10 :
    pcp024_odBoxOk 2
      ⟨117, 118, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_11 :
    pcp024_odBoxOk 2
      ⟨118, 119, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_12 :
    pcp024_odBoxOk 2
      ⟨119, 120, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_13 :
    pcp024_odBoxOk 2
      ⟨120, 121, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_14 :
    pcp024_odBoxOk 2
      ⟨121, 122, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_15 :
    pcp024_odBoxOk 2
      ⟨122, 123, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_16 :
    pcp024_odBoxOk 2
      ⟨123, 124, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_17 :
    pcp024_odBoxOk 2
      ⟨124, 125, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_18 :
    pcp024_odBoxOk 2
      ⟨250, 251, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_19 :
    pcp024_odBoxOk 2
      ⟨251, 252, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_20 :
    pcp024_odBoxOk 2
      ⟨252, 253, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_21 :
    pcp024_odBoxOk 2
      ⟨253, 254, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_22 :
    pcp024_odBoxOk 2
      ⟨254, 255, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_23 :
    pcp024_odBoxOk 2
      ⟨255, 256, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_24 :
    pcp024_odBoxOk 2
      ⟨256, 257, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_25 :
    pcp024_odBoxOk 2
      ⟨257, 258, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_26 :
    pcp024_odBoxOk 2
      ⟨516, 517, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_27 :
    pcp024_odBoxOk 2
      ⟨517, 518, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_28 :
    pcp024_odBoxOk 2
      ⟨518, 519, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_29 :
    pcp024_odBoxOk 2
      ⟨519, 520, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_30 :
    pcp024_odBoxOk 2
      ⟨520, 521, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_31 :
    pcp024_odBoxOk 2
      ⟨1042, 1043, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_32 :
    pcp024_odBoxOk 2
      ⟨1043, 1044, 256, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_33 :
    pcp024_odBoxOk 2
      ⟨1044, 1045, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_34 :
    pcp024_odBoxOk 2
      ⟨2090, 2091, 512, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s0_35 :
    pcp024_odBoxOk 2
      ⟨4182, 4183, 1024, 50, 19, 1, false⟩ = true := by
  decide +kernel
def pcp024_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 10, 1, true⟩, ⟨25, 26, 8, 45, 11, 1, true⟩, ⟨26, 27, 8, 45, 12, 4, true⟩,
   ⟨54, 55, 16, 45, 10, 1, true⟩, ⟨55, 56, 16, 45, 11, 1, true⟩, ⟨112, 113, 32, 45, 10, 1, false⟩,
   ⟨113, 114, 32, 45, 10, 1, false⟩, ⟨114, 115, 32, 45, 11, 1, false⟩,
   ⟨115, 116, 32, 45, 11, 1, false⟩, ⟨116, 117, 32, 45, 11, 1, false⟩,
   ⟨117, 118, 32, 45, 11, 1, false⟩, ⟨118, 119, 32, 45, 11, 1, false⟩,
   ⟨119, 120, 32, 45, 11, 1, false⟩, ⟨120, 121, 32, 45, 12, 1, false⟩,
   ⟨121, 122, 32, 45, 12, 1, false⟩, ⟨122, 123, 32, 45, 13, 1, false⟩,
   ⟨123, 124, 32, 45, 13, 1, false⟩, ⟨124, 125, 32, 45, 14, 1, false⟩,
   ⟨250, 251, 64, 45, 12, 1, false⟩, ⟨251, 252, 64, 45, 12, 1, false⟩,
   ⟨252, 253, 64, 45, 13, 1, false⟩, ⟨253, 254, 64, 45, 13, 1, false⟩,
   ⟨254, 255, 64, 45, 13, 1, false⟩, ⟨255, 256, 64, 45, 13, 1, false⟩,
   ⟨256, 257, 64, 44, 14, 1, false⟩, ⟨257, 258, 64, 44, 15, 1, false⟩,
   ⟨516, 517, 128, 44, 13, 1, false⟩, ⟨517, 518, 128, 44, 14, 1, false⟩,
   ⟨518, 519, 128, 44, 14, 1, false⟩, ⟨519, 520, 128, 44, 15, 1, false⟩,
   ⟨520, 521, 128, 44, 15, 1, false⟩, ⟨1042, 1043, 256, 50, 15, 1, false⟩,
   ⟨1043, 1044, 256, 50, 15, 1, false⟩, ⟨1044, 1045, 256, 50, 17, 1, false⟩,
   ⟨2090, 2091, 512, 50, 17, 1, false⟩, ⟨4182, 4183, 1024, 50, 19, 1, false⟩]
theorem pcp024_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 4183 1024 24 8 pcp024_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s0_35 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od2_s0 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 2
        24 8 4183 1024) :=
  pcp024_oddSeg 2 24 8 (by decide) 4183 1024 (by decide)
    pcp024_od2_s0_boxes rfl pcp024_od2_s0_ok

theorem pcp024_od2_s1_0 :
    pcp024_odBoxOk 2
      ⟨4263, 4265, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_1 :
    pcp024_odBoxOk 2
      ⟨4265, 4269, 1024, 50, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_2 :
    pcp024_odBoxOk 2
      ⟨4269, 4277, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_3 :
    pcp024_odBoxOk 2
      ⟨4277, 4285, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_4 :
    pcp024_odBoxOk 2
      ⟨4285, 4293, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_5 :
    pcp024_odBoxOk 2
      ⟨4293, 4301, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_6 :
    pcp024_odBoxOk 2
      ⟨4301, 4317, 1024, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_7 :
    pcp024_odBoxOk 2
      ⟨4317, 4333, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_8 :
    pcp024_odBoxOk 2
      ⟨4333, 4349, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_9 :
    pcp024_odBoxOk 2
      ⟨4349, 4365, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_10 :
    pcp024_odBoxOk 2
      ⟨4365, 4381, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_11 :
    pcp024_odBoxOk 2
      ⟨4381, 4397, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_12 :
    pcp024_odBoxOk 2
      ⟨4397, 4413, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_13 :
    pcp024_odBoxOk 2
      ⟨4413, 4429, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_14 :
    pcp024_odBoxOk 2
      ⟨4429, 4445, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_15 :
    pcp024_odBoxOk 2
      ⟨4445, 4477, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_16 :
    pcp024_odBoxOk 2
      ⟨4477, 4509, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_17 :
    pcp024_odBoxOk 2
      ⟨4509, 4541, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_18 :
    pcp024_odBoxOk 2
      ⟨4541, 4573, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_19 :
    pcp024_odBoxOk 2
      ⟨4573, 4605, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_20 :
    pcp024_odBoxOk 2
      ⟨4605, 4637, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_21 :
    pcp024_odBoxOk 2
      ⟨4637, 4669, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_22 :
    pcp024_odBoxOk 2
      ⟨4669, 4701, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_23 :
    pcp024_odBoxOk 2
      ⟨4701, 4733, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_24 :
    pcp024_odBoxOk 2
      ⟨4733, 4765, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_25 :
    pcp024_odBoxOk 2
      ⟨4765, 4797, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_26 :
    pcp024_odBoxOk 2
      ⟨4797, 4829, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_27 :
    pcp024_odBoxOk 2
      ⟨4829, 4861, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_28 :
    pcp024_odBoxOk 2
      ⟨4861, 4893, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_29 :
    pcp024_odBoxOk 2
      ⟨4893, 4925, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_30 :
    pcp024_odBoxOk 2
      ⟨4925, 4957, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_31 :
    pcp024_odBoxOk 2
      ⟨4957, 4989, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_32 :
    pcp024_odBoxOk 2
      ⟨4989, 5021, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_33 :
    pcp024_odBoxOk 2
      ⟨5021, 5053, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_34 :
    pcp024_odBoxOk 2
      ⟨5053, 5085, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_35 :
    pcp024_odBoxOk 2
      ⟨5085, 5117, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_36 :
    pcp024_odBoxOk 2
      ⟨5117, 5149, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_37 :
    pcp024_odBoxOk 2
      ⟨5149, 5181, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_38 :
    pcp024_odBoxOk 2
      ⟨5181, 5213, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_39 :
    pcp024_odBoxOk 2
      ⟨5213, 5245, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_40 :
    pcp024_odBoxOk 2
      ⟨5245, 5277, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_41 :
    pcp024_odBoxOk 2
      ⟨5277, 5309, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_42 :
    pcp024_odBoxOk 2
      ⟨5309, 5341, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_43 :
    pcp024_odBoxOk 2
      ⟨5341, 5373, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_44 :
    pcp024_odBoxOk 2
      ⟨5373, 5405, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_45 :
    pcp024_odBoxOk 2
      ⟨5405, 5437, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_46 :
    pcp024_odBoxOk 2
      ⟨5437, 5469, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_47 :
    pcp024_odBoxOk 2
      ⟨5469, 5501, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_48 :
    pcp024_odBoxOk 2
      ⟨5501, 5533, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_49 :
    pcp024_odBoxOk 2
      ⟨5533, 5565, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_50 :
    pcp024_odBoxOk 2
      ⟨5565, 5597, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_51 :
    pcp024_odBoxOk 2
      ⟨5597, 5629, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_52 :
    pcp024_odBoxOk 2
      ⟨5629, 5645, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_53 :
    pcp024_odBoxOk 2
      ⟨5645, 5661, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_54 :
    pcp024_odBoxOk 2
      ⟨5661, 5677, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_55 :
    pcp024_odBoxOk 2
      ⟨5677, 5693, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_56 :
    pcp024_odBoxOk 2
      ⟨5693, 5709, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_57 :
    pcp024_odBoxOk 2
      ⟨5709, 5725, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_58 :
    pcp024_odBoxOk 2
      ⟨5725, 5741, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_59 :
    pcp024_odBoxOk 2
      ⟨5741, 5757, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_60 :
    pcp024_odBoxOk 2
      ⟨5757, 5773, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_61 :
    pcp024_odBoxOk 2
      ⟨5773, 5789, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_62 :
    pcp024_odBoxOk 2
      ⟨5789, 5805, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_63 :
    pcp024_odBoxOk 2
      ⟨5805, 5821, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_64 :
    pcp024_odBoxOk 2
      ⟨5821, 5829, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_65 :
    pcp024_odBoxOk 2
      ⟨5829, 5837, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_66 :
    pcp024_odBoxOk 2
      ⟨5837, 5845, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_67 :
    pcp024_odBoxOk 2
      ⟨5845, 5853, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_68 :
    pcp024_odBoxOk 2
      ⟨5853, 5861, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_69 :
    pcp024_odBoxOk 2
      ⟨5861, 5869, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_70 :
    pcp024_odBoxOk 2
      ⟨5869, 5877, 1024, 43, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_71 :
    pcp024_odBoxOk 2
      ⟨5877, 5881, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_72 :
    pcp024_odBoxOk 2
      ⟨5881, 5885, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_73 :
    pcp024_odBoxOk 2
      ⟨5885, 5887, 1024, 49, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s1_74 :
    pcp024_odBoxOk 2
      ⟨5887, 5889, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
def pcp024_od2_s1_boxes : List OddFastBox :=
  [⟨4263, 4265, 1024, 50, 15, 1, false⟩, ⟨4265, 4269, 1024, 50, 15, 1, false⟩,
   ⟨4269, 4277, 1024, 44, 16, 1, false⟩, ⟨4277, 4285, 1024, 44, 15, 1, false⟩,
   ⟨4285, 4293, 1024, 44, 15, 1, false⟩, ⟨4293, 4301, 1024, 44, 14, 1, false⟩,
   ⟨4301, 4317, 1024, 44, 16, 1, false⟩, ⟨4317, 4333, 1024, 44, 15, 1, false⟩,
   ⟨4333, 4349, 1024, 44, 14, 1, false⟩, ⟨4349, 4365, 1024, 44, 13, 1, false⟩,
   ⟨4365, 4381, 1024, 44, 13, 1, false⟩, ⟨4381, 4397, 1024, 44, 13, 1, false⟩,
   ⟨4397, 4413, 1024, 44, 13, 1, false⟩, ⟨4413, 4429, 1024, 44, 13, 1, false⟩,
   ⟨4429, 4445, 1024, 44, 13, 1, false⟩, ⟨4445, 4477, 1024, 44, 15, 1, false⟩,
   ⟨4477, 4509, 1024, 44, 13, 1, false⟩, ⟨4509, 4541, 1024, 44, 13, 1, false⟩,
   ⟨4541, 4573, 1024, 44, 13, 1, false⟩, ⟨4573, 4605, 1024, 44, 13, 1, false⟩,
   ⟨4605, 4637, 1024, 44, 12, 1, false⟩, ⟨4637, 4669, 1024, 44, 12, 1, false⟩,
   ⟨4669, 4701, 1024, 44, 12, 1, false⟩, ⟨4701, 4733, 1024, 44, 12, 1, false⟩,
   ⟨4733, 4765, 1024, 44, 12, 1, false⟩, ⟨4765, 4797, 1024, 44, 12, 1, false⟩,
   ⟨4797, 4829, 1024, 44, 12, 1, false⟩, ⟨4829, 4861, 1024, 44, 11, 1, false⟩,
   ⟨4861, 4893, 1024, 44, 11, 1, false⟩, ⟨4893, 4925, 1024, 44, 11, 1, false⟩,
   ⟨4925, 4957, 1024, 44, 11, 1, false⟩, ⟨4957, 4989, 1024, 44, 11, 1, false⟩,
   ⟨4989, 5021, 1024, 44, 11, 1, false⟩, ⟨5021, 5053, 1024, 44, 11, 1, false⟩,
   ⟨5053, 5085, 1024, 44, 11, 1, false⟩, ⟨5085, 5117, 1024, 44, 11, 1, false⟩,
   ⟨5117, 5149, 1024, 44, 11, 1, false⟩, ⟨5149, 5181, 1024, 43, 11, 1, false⟩,
   ⟨5181, 5213, 1024, 43, 11, 1, false⟩, ⟨5213, 5245, 1024, 43, 12, 1, false⟩,
   ⟨5245, 5277, 1024, 43, 12, 1, false⟩, ⟨5277, 5309, 1024, 43, 12, 1, false⟩,
   ⟨5309, 5341, 1024, 43, 12, 1, false⟩, ⟨5341, 5373, 1024, 43, 12, 1, false⟩,
   ⟨5373, 5405, 1024, 43, 12, 1, false⟩, ⟨5405, 5437, 1024, 43, 12, 1, false⟩,
   ⟨5437, 5469, 1024, 43, 12, 1, false⟩, ⟨5469, 5501, 1024, 43, 13, 1, false⟩,
   ⟨5501, 5533, 1024, 43, 13, 1, false⟩, ⟨5533, 5565, 1024, 43, 13, 1, false⟩,
   ⟨5565, 5597, 1024, 43, 13, 1, false⟩, ⟨5597, 5629, 1024, 43, 14, 1, false⟩,
   ⟨5629, 5645, 1024, 43, 12, 1, false⟩, ⟨5645, 5661, 1024, 43, 12, 1, false⟩,
   ⟨5661, 5677, 1024, 43, 12, 1, false⟩, ⟨5677, 5693, 1024, 43, 13, 1, false⟩,
   ⟨5693, 5709, 1024, 43, 13, 1, false⟩, ⟨5709, 5725, 1024, 43, 13, 1, false⟩,
   ⟨5725, 5741, 1024, 43, 13, 1, false⟩, ⟨5741, 5757, 1024, 43, 13, 1, false⟩,
   ⟨5757, 5773, 1024, 43, 13, 1, false⟩, ⟨5773, 5789, 1024, 43, 14, 1, false⟩,
   ⟨5789, 5805, 1024, 43, 14, 1, false⟩, ⟨5805, 5821, 1024, 43, 15, 1, false⟩,
   ⟨5821, 5829, 1024, 43, 13, 1, false⟩, ⟨5829, 5837, 1024, 43, 14, 1, false⟩,
   ⟨5837, 5845, 1024, 43, 14, 1, false⟩, ⟨5845, 5853, 1024, 43, 14, 1, false⟩,
   ⟨5853, 5861, 1024, 43, 15, 1, false⟩, ⟨5861, 5869, 1024, 43, 15, 1, false⟩,
   ⟨5869, 5877, 1024, 43, 17, 1, false⟩, ⟨5877, 5881, 1024, 49, 15, 1, false⟩,
   ⟨5881, 5885, 1024, 49, 16, 1, false⟩, ⟨5885, 5887, 1024, 49, 16, 1, false⟩,
   ⟨5887, 5889, 1024, 49, 17, 1, false⟩]
theorem pcp024_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 5889 1024 4263 1024 pcp024_od2_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp024_od2_s1 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 2
        4263 1024 5889 1024) :=
  pcp024_oddSeg 2 4263 1024 (by decide) 5889 1024 (by decide)
    pcp024_od2_s1_boxes rfl pcp024_od2_s1_ok

theorem pcp024_od2_s2_0 :
    pcp024_odBoxOk 2
      ⟨5985, 5989, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_1 :
    pcp024_odBoxOk 2
      ⟨5989, 5997, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_2 :
    pcp024_odBoxOk 2
      ⟨5997, 6005, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_3 :
    pcp024_odBoxOk 2
      ⟨6005, 6013, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_4 :
    pcp024_odBoxOk 2
      ⟨6013, 6021, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_5 :
    pcp024_odBoxOk 2
      ⟨6021, 6029, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_6 :
    pcp024_odBoxOk 2
      ⟨6029, 6037, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_7 :
    pcp024_odBoxOk 2
      ⟨6037, 6053, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_8 :
    pcp024_odBoxOk 2
      ⟨6053, 6069, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_9 :
    pcp024_odBoxOk 2
      ⟨6069, 6085, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_10 :
    pcp024_odBoxOk 2
      ⟨6085, 6101, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_11 :
    pcp024_odBoxOk 2
      ⟨6101, 6117, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_12 :
    pcp024_odBoxOk 2
      ⟨6117, 6133, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_13 :
    pcp024_odBoxOk 2
      ⟨6133, 6149, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_14 :
    pcp024_odBoxOk 2
      ⟨6149, 6165, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_15 :
    pcp024_odBoxOk 2
      ⟨6165, 6181, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_16 :
    pcp024_odBoxOk 2
      ⟨6181, 6197, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_17 :
    pcp024_odBoxOk 2
      ⟨6197, 6229, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_18 :
    pcp024_odBoxOk 2
      ⟨6229, 6261, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_19 :
    pcp024_odBoxOk 2
      ⟨6261, 6293, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_20 :
    pcp024_odBoxOk 2
      ⟨6293, 6325, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_21 :
    pcp024_odBoxOk 2
      ⟨6325, 6357, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_22 :
    pcp024_odBoxOk 2
      ⟨6357, 6389, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_23 :
    pcp024_odBoxOk 2
      ⟨6389, 6421, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_24 :
    pcp024_odBoxOk 2
      ⟨6421, 6453, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_25 :
    pcp024_odBoxOk 2
      ⟨6453, 6485, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_26 :
    pcp024_odBoxOk 2
      ⟨6485, 6517, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_27 :
    pcp024_odBoxOk 2
      ⟨6517, 6549, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_28 :
    pcp024_odBoxOk 2
      ⟨6549, 6581, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_29 :
    pcp024_odBoxOk 2
      ⟨6581, 6613, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_30 :
    pcp024_odBoxOk 2
      ⟨6613, 6645, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_31 :
    pcp024_odBoxOk 2
      ⟨6645, 6709, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_32 :
    pcp024_odBoxOk 2
      ⟨6709, 6773, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_33 :
    pcp024_odBoxOk 2
      ⟨6773, 6837, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_34 :
    pcp024_odBoxOk 2
      ⟨6837, 6901, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_35 :
    pcp024_odBoxOk 2
      ⟨6901, 6965, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_36 :
    pcp024_odBoxOk 2
      ⟨6965, 7029, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_37 :
    pcp024_odBoxOk 2
      ⟨7029, 7093, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_38 :
    pcp024_odBoxOk 2
      ⟨7093, 7157, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_39 :
    pcp024_odBoxOk 2
      ⟨7157, 7221, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_40 :
    pcp024_odBoxOk 2
      ⟨7221, 7285, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_41 :
    pcp024_odBoxOk 2
      ⟨7285, 7349, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_42 :
    pcp024_odBoxOk 2
      ⟨7349, 7413, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_43 :
    pcp024_odBoxOk 2
      ⟨7413, 7477, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_44 :
    pcp024_odBoxOk 2
      ⟨7477, 7541, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_45 :
    pcp024_odBoxOk 2
      ⟨7541, 7605, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_46 :
    pcp024_odBoxOk 2
      ⟨7605, 7669, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_47 :
    pcp024_odBoxOk 2
      ⟨7669, 7733, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_48 :
    pcp024_odBoxOk 2
      ⟨7733, 7797, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_49 :
    pcp024_odBoxOk 2
      ⟨7797, 7861, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_50 :
    pcp024_odBoxOk 2
      ⟨7861, 7989, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_51 :
    pcp024_odBoxOk 2
      ⟨7989, 8117, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_52 :
    pcp024_odBoxOk 2
      ⟨8117, 8245, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_53 :
    pcp024_odBoxOk 2
      ⟨8245, 8373, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_54 :
    pcp024_odBoxOk 2
      ⟨8373, 8501, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_55 :
    pcp024_odBoxOk 2
      ⟨8501, 8629, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_56 :
    pcp024_odBoxOk 2
      ⟨8629, 8757, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_57 :
    pcp024_odBoxOk 2
      ⟨8757, 8885, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_58 :
    pcp024_odBoxOk 2
      ⟨8885, 9013, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_59 :
    pcp024_odBoxOk 2
      ⟨9013, 9141, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_60 :
    pcp024_odBoxOk 2
      ⟨9141, 9269, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_61 :
    pcp024_odBoxOk 2
      ⟨9269, 9397, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_62 :
    pcp024_odBoxOk 2
      ⟨9397, 9525, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_63 :
    pcp024_odBoxOk 2
      ⟨9525, 9653, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_64 :
    pcp024_odBoxOk 2
      ⟨9653, 9781, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_65 :
    pcp024_odBoxOk 2
      ⟨9781, 9909, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_66 :
    pcp024_odBoxOk 2
      ⟨9909, 10037, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_67 :
    pcp024_odBoxOk 2
      ⟨10037, 10165, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_68 :
    pcp024_odBoxOk 2
      ⟨10165, 10293, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_69 :
    pcp024_odBoxOk 2
      ⟨10293, 10421, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_70 :
    pcp024_odBoxOk 2
      ⟨10421, 10549, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_71 :
    pcp024_odBoxOk 2
      ⟨10549, 10677, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_72 :
    pcp024_odBoxOk 2
      ⟨10677, 10805, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_73 :
    pcp024_odBoxOk 2
      ⟨10805, 11061, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_74 :
    pcp024_odBoxOk 2
      ⟨11061, 11317, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_75 :
    pcp024_odBoxOk 2
      ⟨11317, 11573, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_76 :
    pcp024_odBoxOk 2
      ⟨11573, 11829, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_77 :
    pcp024_odBoxOk 2
      ⟨11829, 12085, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_78 :
    pcp024_odBoxOk 2
      ⟨12085, 12341, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_79 :
    pcp024_odBoxOk 2
      ⟨12341, 12597, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_80 :
    pcp024_odBoxOk 2
      ⟨12597, 12853, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_81 :
    pcp024_odBoxOk 2
      ⟨12853, 13109, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_82 :
    pcp024_odBoxOk 2
      ⟨13109, 13365, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_83 :
    pcp024_odBoxOk 2
      ⟨13365, 13621, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_84 :
    pcp024_odBoxOk 2
      ⟨13621, 13877, 1024, 35, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_85 :
    pcp024_odBoxOk 2
      ⟨13877, 14133, 1024, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_86 :
    pcp024_odBoxOk 2
      ⟨14133, 14389, 1024, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_87 :
    pcp024_odBoxOk 2
      ⟨14389, 14645, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_88 :
    pcp024_odBoxOk 2
      ⟨14645, 14901, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_89 :
    pcp024_odBoxOk 2
      ⟨14901, 15157, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_90 :
    pcp024_odBoxOk 2
      ⟨15157, 15413, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_91 :
    pcp024_odBoxOk 2
      ⟨15413, 15925, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_92 :
    pcp024_odBoxOk 2
      ⟨15925, 16437, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_93 :
    pcp024_odBoxOk 2
      ⟨16437, 16949, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_94 :
    pcp024_odBoxOk 2
      ⟨16949, 17461, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_95 :
    pcp024_odBoxOk 2
      ⟨17461, 17973, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_96 :
    pcp024_odBoxOk 2
      ⟨17973, 18485, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_97 :
    pcp024_odBoxOk 2
      ⟨18485, 18997, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_98 :
    pcp024_odBoxOk 2
      ⟨18997, 19509, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_99 :
    pcp024_odBoxOk 2
      ⟨19509, 20021, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_100 :
    pcp024_odBoxOk 2
      ⟨20021, 20533, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_101 :
    pcp024_odBoxOk 2
      ⟨20533, 21045, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_102 :
    pcp024_odBoxOk 2
      ⟨21045, 21557, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_103 :
    pcp024_odBoxOk 2
      ⟨21557, 22069, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_104 :
    pcp024_odBoxOk 2
      ⟨22069, 22581, 1024, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_105 :
    pcp024_odBoxOk 2
      ⟨22581, 23093, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_106 :
    pcp024_odBoxOk 2
      ⟨23093, 23605, 1024, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_107 :
    pcp024_odBoxOk 2
      ⟨23605, 24629, 1024, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_108 :
    pcp024_odBoxOk 2
      ⟨24629, 25653, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_109 :
    pcp024_odBoxOk 2
      ⟨25653, 26677, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_110 :
    pcp024_odBoxOk 2
      ⟨26677, 27701, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_111 :
    pcp024_odBoxOk 2
      ⟨27701, 28725, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_112 :
    pcp024_odBoxOk 2
      ⟨28725, 29749, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_113 :
    pcp024_odBoxOk 2
      ⟨29749, 30773, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_114 :
    pcp024_odBoxOk 2
      ⟨30773, 31797, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_115 :
    pcp024_odBoxOk 2
      ⟨31797, 32821, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_116 :
    pcp024_odBoxOk 2
      ⟨32821, 33845, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_117 :
    pcp024_odBoxOk 2
      ⟨33845, 34869, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_118 :
    pcp024_odBoxOk 2
      ⟨34869, 35893, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_119 :
    pcp024_odBoxOk 2
      ⟨35893, 36917, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_120 :
    pcp024_odBoxOk 2
      ⟨36917, 37941, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_121 :
    pcp024_odBoxOk 2
      ⟨37941, 38965, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_122 :
    pcp024_odBoxOk 2
      ⟨38965, 39989, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_123 :
    pcp024_odBoxOk 2
      ⟨39989, 42037, 1024, 9, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_124 :
    pcp024_odBoxOk 2
      ⟨42037, 44085, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_125 :
    pcp024_odBoxOk 2
      ⟨44085, 46133, 1024, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_126 :
    pcp024_odBoxOk 2
      ⟨92266, 95285, 2048, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp024_od2_s2_127 :
    pcp024_odBoxOk 2
      ⟨95285, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp024_od2_s2_boxes_c0 : List OddFastBox :=
  [⟨5985, 5989, 1024, 49, 15, 1, false⟩, ⟨5989, 5997, 1024, 43, 15, 1, false⟩,
   ⟨5997, 6005, 1024, 43, 15, 1, false⟩, ⟨6005, 6013, 1024, 43, 14, 1, false⟩,
   ⟨6013, 6021, 1024, 43, 14, 1, false⟩, ⟨6021, 6029, 1024, 43, 13, 1, false⟩,
   ⟨6029, 6037, 1024, 43, 13, 1, false⟩, ⟨6037, 6053, 1024, 43, 15, 1, false⟩,
   ⟨6053, 6069, 1024, 43, 14, 1, false⟩, ⟨6069, 6085, 1024, 43, 13, 1, false⟩,
   ⟨6085, 6101, 1024, 43, 13, 1, false⟩, ⟨6101, 6117, 1024, 43, 13, 1, false⟩,
   ⟨6117, 6133, 1024, 43, 13, 1, false⟩, ⟨6133, 6149, 1024, 43, 12, 1, false⟩,
   ⟨6149, 6165, 1024, 42, 12, 1, false⟩, ⟨6165, 6181, 1024, 42, 12, 1, false⟩,
   ⟨6181, 6197, 1024, 42, 12, 1, false⟩, ⟨6197, 6229, 1024, 42, 13, 1, false⟩,
   ⟨6229, 6261, 1024, 42, 13, 1, false⟩, ⟨6261, 6293, 1024, 42, 12, 1, false⟩,
   ⟨6293, 6325, 1024, 42, 12, 1, false⟩, ⟨6325, 6357, 1024, 42, 12, 1, false⟩,
   ⟨6357, 6389, 1024, 42, 11, 1, false⟩, ⟨6389, 6421, 1024, 42, 11, 1, false⟩,
   ⟨6421, 6453, 1024, 42, 11, 1, false⟩, ⟨6453, 6485, 1024, 42, 11, 1, false⟩,
   ⟨6485, 6517, 1024, 42, 11, 1, false⟩, ⟨6517, 6549, 1024, 42, 11, 1, false⟩,
   ⟨6549, 6581, 1024, 42, 10, 1, false⟩, ⟨6581, 6613, 1024, 42, 10, 1, false⟩,
   ⟨6613, 6645, 1024, 42, 10, 1, false⟩, ⟨6645, 6709, 1024, 42, 12, 1, false⟩,
   ⟨6709, 6773, 1024, 42, 11, 1, false⟩, ⟨6773, 6837, 1024, 42, 11, 1, false⟩,
   ⟨6837, 6901, 1024, 42, 11, 1, false⟩, ⟨6901, 6965, 1024, 42, 10, 1, false⟩,
   ⟨6965, 7029, 1024, 42, 10, 1, false⟩, ⟨7029, 7093, 1024, 42, 10, 1, false⟩,
   ⟨7093, 7157, 1024, 42, 10, 1, false⟩, ⟨7157, 7221, 1024, 42, 9, 1, false⟩,
   ⟨7221, 7285, 1024, 41, 9, 1, false⟩, ⟨7285, 7349, 1024, 41, 9, 1, false⟩,
   ⟨7349, 7413, 1024, 41, 9, 1, false⟩, ⟨7413, 7477, 1024, 41, 9, 1, false⟩,
   ⟨7477, 7541, 1024, 41, 9, 1, false⟩, ⟨7541, 7605, 1024, 41, 9, 1, false⟩,
   ⟨7605, 7669, 1024, 41, 9, 1, false⟩, ⟨7669, 7733, 1024, 41, 9, 1, false⟩,
   ⟨7733, 7797, 1024, 41, 8, 1, false⟩, ⟨7797, 7861, 1024, 41, 8, 1, false⟩,
   ⟨7861, 7989, 1024, 41, 11, 1, false⟩, ⟨7989, 8117, 1024, 41, 10, 1, false⟩,
   ⟨8117, 8245, 1024, 41, 9, 1, false⟩, ⟨8245, 8373, 1024, 40, 9, 1, false⟩,
   ⟨8373, 8501, 1024, 40, 9, 1, false⟩, ⟨8501, 8629, 1024, 40, 9, 1, false⟩,
   ⟨8629, 8757, 1024, 40, 8, 1, false⟩, ⟨8757, 8885, 1024, 40, 8, 1, false⟩,
   ⟨8885, 9013, 1024, 40, 8, 1, false⟩, ⟨9013, 9141, 1024, 40, 8, 1, false⟩]
def pcp024_od2_s2_boxes_c1 : List OddFastBox :=
  [⟨9141, 9269, 1024, 40, 7, 1, false⟩, ⟨9269, 9397, 1024, 39, 7, 1, false⟩,
   ⟨9397, 9525, 1024, 39, 7, 1, false⟩, ⟨9525, 9653, 1024, 39, 7, 1, false⟩,
   ⟨9653, 9781, 1024, 39, 7, 1, false⟩, ⟨9781, 9909, 1024, 39, 7, 1, false⟩,
   ⟨9909, 10037, 1024, 39, 7, 1, false⟩, ⟨10037, 10165, 1024, 39, 7, 1, false⟩,
   ⟨10165, 10293, 1024, 39, 7, 1, false⟩, ⟨10293, 10421, 1024, 38, 7, 1, false⟩,
   ⟨10421, 10549, 1024, 38, 6, 1, false⟩, ⟨10549, 10677, 1024, 38, 6, 1, false⟩,
   ⟨10677, 10805, 1024, 38, 6, 1, false⟩, ⟨10805, 11061, 1024, 38, 9, 1, false⟩,
   ⟨11061, 11317, 1024, 38, 8, 1, false⟩, ⟨11317, 11573, 1024, 37, 7, 1, false⟩,
   ⟨11573, 11829, 1024, 37, 7, 1, false⟩, ⟨11829, 12085, 1024, 37, 7, 1, false⟩,
   ⟨12085, 12341, 1024, 37, 6, 1, false⟩, ⟨12341, 12597, 1024, 36, 6, 1, false⟩,
   ⟨12597, 12853, 1024, 36, 6, 1, false⟩, ⟨12853, 13109, 1024, 36, 6, 1, false⟩,
   ⟨13109, 13365, 1024, 36, 5, 1, false⟩, ⟨13365, 13621, 1024, 35, 7, 0, false⟩,
   ⟨13621, 13877, 1024, 35, 7, 0, false⟩, ⟨13877, 14133, 1024, 35, 6, 0, false⟩,
   ⟨14133, 14389, 1024, 35, 5, 0, false⟩, ⟨14389, 14645, 1024, 34, 5, 0, false⟩,
   ⟨14645, 14901, 1024, 34, 5, 0, false⟩, ⟨14901, 15157, 1024, 34, 5, 0, false⟩,
   ⟨15157, 15413, 1024, 34, 5, 0, false⟩, ⟨15413, 15925, 1024, 33, 7, 1, false⟩,
   ⟨15925, 16437, 1024, 33, 6, 1, false⟩, ⟨16437, 16949, 1024, 32, 7, 0, false⟩,
   ⟨16949, 17461, 1024, 32, 6, 0, false⟩, ⟨17461, 17973, 1024, 31, 5, 0, false⟩,
   ⟨17973, 18485, 1024, 31, 5, 0, false⟩, ⟨18485, 18997, 1024, 30, 5, 0, false⟩,
   ⟨18997, 19509, 1024, 30, 5, 0, false⟩, ⟨19509, 20021, 1024, 29, 5, 0, false⟩,
   ⟨20021, 20533, 1024, 29, 5, 0, false⟩, ⟨20533, 21045, 1024, 28, 5, 0, false⟩,
   ⟨21045, 21557, 1024, 28, 5, 0, false⟩, ⟨21557, 22069, 1024, 27, 5, 0, false⟩,
   ⟨22069, 22581, 1024, 27, 4, 0, false⟩, ⟨22581, 23093, 1024, 26, 4, 0, false⟩,
   ⟨23093, 23605, 1024, 26, 4, 0, false⟩, ⟨23605, 24629, 1024, 25, 7, 1, false⟩,
   ⟨24629, 25653, 1024, 24, 6, 0, false⟩, ⟨25653, 26677, 1024, 23, 5, 0, false⟩,
   ⟨26677, 27701, 1024, 22, 5, 0, false⟩, ⟨27701, 28725, 1024, 21, 5, 0, false⟩,
   ⟨28725, 29749, 1024, 20, 5, 0, false⟩, ⟨29749, 30773, 1024, 19, 5, 0, false⟩,
   ⟨30773, 31797, 1024, 18, 5, 0, false⟩, ⟨31797, 32821, 1024, 17, 5, 0, false⟩,
   ⟨32821, 33845, 1024, 16, 4, 0, false⟩, ⟨33845, 34869, 1024, 15, 4, 0, false⟩,
   ⟨34869, 35893, 1024, 14, 4, 0, false⟩, ⟨35893, 36917, 1024, 13, 4, 0, false⟩]
def pcp024_od2_s2_boxes_c2 : List OddFastBox :=
  [⟨36917, 37941, 1024, 12, 4, 0, false⟩, ⟨37941, 38965, 1024, 11, 4, 0, false⟩,
   ⟨38965, 39989, 1024, 10, 4, 0, false⟩, ⟨39989, 42037, 1024, 9, 7, 0, false⟩,
   ⟨42037, 44085, 1024, 7, 5, 0, false⟩, ⟨44085, 46133, 1024, 5, 5, 0, false⟩,
   ⟨92266, 95285, 2048, 3, 3, 0, false⟩, ⟨95285, 98304, 2048, 2, 2, 0, false⟩]
def pcp024_od2_s2_boxes : List OddFastBox :=
  pcp024_od2_s2_boxes_c0 ++ pcp024_od2_s2_boxes_c1 ++ pcp024_od2_s2_boxes_c2
private theorem pcp024_od2_s2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 98304 2048
      9141 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 98304 2048
      5985 1024 (pcp024_od2_s2_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_59 <|
  hr
private theorem pcp024_od2_s2_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 98304 2048
      36917 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 98304 2048
      9141 1024 (pcp024_od2_s2_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_119 <|
  hr
private theorem pcp024_od2_s2_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 98304 2048
      36917 1024 pcp024_od2_s2_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp024_od2_s2_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp024_od2_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp024_pPos pcp024_pNeg pcp024_pPosCol pcp024_pNegCol
      5170 5177 13970 13980 10000 2 48 1 98304 2048
      5985 1024 pcp024_od2_s2_boxes = true :=
  pcp024_od2_s2_ok_s0 <|
  pcp024_od2_s2_ok_s1 <|
  pcp024_od2_s2_ok_last

theorem pcp024_od2_s2 :
    OnRect 5170 5177 13970 13980 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp024_alpha 48 1 2
        5985 1024 98304 2048) :=
  pcp024_oddSeg 2 5985 1024 (by decide) 98304 2048 (by decide)
    pcp024_od2_s2_boxes rfl pcp024_od2_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
