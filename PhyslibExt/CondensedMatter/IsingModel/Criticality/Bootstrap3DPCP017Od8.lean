/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP017Core

/-!
# Parent Odd Continuum Chunk 8 for `[517/1000,324/625]x[2767/2000,5549/4000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp017_od8_s0_0 :
    pcp017_odBoxOk 8
      ⟨72, 73, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_1 :
    pcp017_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_2 :
    pcp017_odBoxOk 8
      ⟨74, 75, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_3 :
    pcp017_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_4 :
    pcp017_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_5 :
    pcp017_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_6 :
    pcp017_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_7 :
    pcp017_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_8 :
    pcp017_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_9 :
    pcp017_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_10 :
    pcp017_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_11 :
    pcp017_odBoxOk 8
      ⟨316, 317, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_12 :
    pcp017_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_13 :
    pcp017_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_14 :
    pcp017_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_15 :
    pcp017_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_16 :
    pcp017_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_17 :
    pcp017_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_18 :
    pcp017_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_19 :
    pcp017_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_20 :
    pcp017_odBoxOk 8
      ⟨648, 649, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_21 :
    pcp017_odBoxOk 8
      ⟨649, 650, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_22 :
    pcp017_odBoxOk 8
      ⟨1300, 1301, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_23 :
    pcp017_odBoxOk 8
      ⟨1301, 1302, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_24 :
    pcp017_odBoxOk 8
      ⟨1302, 1303, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_25 :
    pcp017_odBoxOk 8
      ⟨1303, 1304, 128, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_26 :
    pcp017_odBoxOk 8
      ⟨2608, 2609, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_27 :
    pcp017_odBoxOk 8
      ⟨5218, 5219, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s0_28 :
    pcp017_odBoxOk 8
      ⟨10438, 10439, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
def pcp017_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 9, 1, true⟩, ⟨73, 74, 8, 39, 9, 1, true⟩, ⟨74, 75, 8, 39, 9, 1, true⟩,
   ⟨150, 151, 16, 39, 7, 1, true⟩, ⟨151, 152, 16, 39, 7, 1, true⟩,
   ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 8, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨157, 158, 16, 39, 10, 1, false⟩,
   ⟨316, 317, 32, 39, 8, 1, false⟩, ⟨317, 318, 32, 39, 9, 1, false⟩,
   ⟨318, 319, 32, 39, 9, 1, false⟩, ⟨319, 320, 32, 39, 9, 1, false⟩,
   ⟨320, 321, 32, 38, 9, 1, false⟩, ⟨321, 322, 32, 38, 10, 1, false⟩,
   ⟨322, 323, 32, 38, 11, 1, false⟩, ⟨646, 647, 64, 38, 10, 1, false⟩,
   ⟨647, 648, 64, 38, 10, 1, false⟩, ⟨648, 649, 64, 38, 11, 1, false⟩,
   ⟨649, 650, 64, 38, 11, 1, false⟩, ⟨1300, 1301, 128, 38, 11, 1, false⟩,
   ⟨1301, 1302, 128, 38, 11, 1, false⟩, ⟨1302, 1303, 128, 38, 11, 1, false⟩,
   ⟨1303, 1304, 128, 38, 13, 1, false⟩, ⟨2608, 2609, 256, 44, 13, 1, false⟩,
   ⟨5218, 5219, 512, 44, 13, 1, false⟩, ⟨10438, 10439, 1024, 44, 14, 1, false⟩]
theorem pcp017_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 8 48 1 10439 1024 72 8 pcp017_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s0_28 <|
  checkOddSegFast_nil (by decide)

theorem pcp017_od8_s0 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 8
        72 8 10439 1024) :=
  pcp017_oddSeg 8 72 8 (by decide) 10439 1024 (by decide)
    pcp017_od8_s0_boxes rfl pcp017_od8_s0_ok

theorem pcp017_od8_s1_0 :
    pcp017_odBoxOk 8
      ⟨10503, 10505, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_1 :
    pcp017_odBoxOk 8
      ⟨10505, 10509, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_2 :
    pcp017_odBoxOk 8
      ⟨10509, 10517, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_3 :
    pcp017_odBoxOk 8
      ⟨10517, 10533, 1024, 38, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_4 :
    pcp017_odBoxOk 8
      ⟨10533, 10549, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_5 :
    pcp017_odBoxOk 8
      ⟨10549, 10565, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_6 :
    pcp017_odBoxOk 8
      ⟨10565, 10581, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_7 :
    pcp017_odBoxOk 8
      ⟨10581, 10597, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_8 :
    pcp017_odBoxOk 8
      ⟨10597, 10629, 1024, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_9 :
    pcp017_odBoxOk 8
      ⟨10629, 10661, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_10 :
    pcp017_odBoxOk 8
      ⟨10661, 10693, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_11 :
    pcp017_odBoxOk 8
      ⟨10693, 10725, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_12 :
    pcp017_odBoxOk 8
      ⟨10725, 10757, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_13 :
    pcp017_odBoxOk 8
      ⟨10757, 10789, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_14 :
    pcp017_odBoxOk 8
      ⟨10789, 10821, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_15 :
    pcp017_odBoxOk 8
      ⟨10821, 10853, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_16 :
    pcp017_odBoxOk 8
      ⟨10853, 10917, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_17 :
    pcp017_odBoxOk 8
      ⟨10917, 10981, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_18 :
    pcp017_odBoxOk 8
      ⟨10981, 11045, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_19 :
    pcp017_odBoxOk 8
      ⟨11045, 11109, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_20 :
    pcp017_odBoxOk 8
      ⟨11109, 11173, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_21 :
    pcp017_odBoxOk 8
      ⟨11173, 11237, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_22 :
    pcp017_odBoxOk 8
      ⟨11237, 11301, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_23 :
    pcp017_odBoxOk 8
      ⟨11301, 11365, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_24 :
    pcp017_odBoxOk 8
      ⟨11365, 11429, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_25 :
    pcp017_odBoxOk 8
      ⟨11429, 11493, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_26 :
    pcp017_odBoxOk 8
      ⟨11493, 11557, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_27 :
    pcp017_odBoxOk 8
      ⟨11557, 11621, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_28 :
    pcp017_odBoxOk 8
      ⟨11621, 11685, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_29 :
    pcp017_odBoxOk 8
      ⟨11685, 11813, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_30 :
    pcp017_odBoxOk 8
      ⟨11813, 11941, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_31 :
    pcp017_odBoxOk 8
      ⟨11941, 12069, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_32 :
    pcp017_odBoxOk 8
      ⟨12069, 12197, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_33 :
    pcp017_odBoxOk 8
      ⟨12197, 12325, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_34 :
    pcp017_odBoxOk 8
      ⟨12325, 12453, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_35 :
    pcp017_odBoxOk 8
      ⟨12453, 12581, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_36 :
    pcp017_odBoxOk 8
      ⟨12581, 12709, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_37 :
    pcp017_odBoxOk 8
      ⟨12709, 12837, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_38 :
    pcp017_odBoxOk 8
      ⟨12837, 12965, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_39 :
    pcp017_odBoxOk 8
      ⟨12965, 13093, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_40 :
    pcp017_odBoxOk 8
      ⟨13093, 13221, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_41 :
    pcp017_odBoxOk 8
      ⟨13221, 13349, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_42 :
    pcp017_odBoxOk 8
      ⟨13349, 13477, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_43 :
    pcp017_odBoxOk 8
      ⟨13477, 13605, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_44 :
    pcp017_odBoxOk 8
      ⟨13605, 13733, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_45 :
    pcp017_odBoxOk 8
      ⟨13733, 13861, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_46 :
    pcp017_odBoxOk 8
      ⟨13861, 13989, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_47 :
    pcp017_odBoxOk 8
      ⟨13989, 14117, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_48 :
    pcp017_odBoxOk 8
      ⟨14117, 14245, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_49 :
    pcp017_odBoxOk 8
      ⟨14245, 14373, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_50 :
    pcp017_odBoxOk 8
      ⟨14373, 14501, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_51 :
    pcp017_odBoxOk 8
      ⟨14501, 14757, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_52 :
    pcp017_odBoxOk 8
      ⟨14757, 15013, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_53 :
    pcp017_odBoxOk 8
      ⟨15013, 15269, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_54 :
    pcp017_odBoxOk 8
      ⟨15269, 15525, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_55 :
    pcp017_odBoxOk 8
      ⟨15525, 15781, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_56 :
    pcp017_odBoxOk 8
      ⟨15781, 16037, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_57 :
    pcp017_odBoxOk 8
      ⟨16037, 16293, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_58 :
    pcp017_odBoxOk 8
      ⟨16293, 16549, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_59 :
    pcp017_odBoxOk 8
      ⟨16549, 16805, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_60 :
    pcp017_odBoxOk 8
      ⟨16805, 17061, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_61 :
    pcp017_odBoxOk 8
      ⟨17061, 17317, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_62 :
    pcp017_odBoxOk 8
      ⟨17317, 17573, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_63 :
    pcp017_odBoxOk 8
      ⟨17573, 17829, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_64 :
    pcp017_odBoxOk 8
      ⟨17829, 18085, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_65 :
    pcp017_odBoxOk 8
      ⟨18085, 18341, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_66 :
    pcp017_odBoxOk 8
      ⟨18341, 18597, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_67 :
    pcp017_odBoxOk 8
      ⟨18597, 18853, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_68 :
    pcp017_odBoxOk 8
      ⟨18853, 19109, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_69 :
    pcp017_odBoxOk 8
      ⟨19109, 19365, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_70 :
    pcp017_odBoxOk 8
      ⟨19365, 19621, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_71 :
    pcp017_odBoxOk 8
      ⟨19621, 20133, 1024, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_72 :
    pcp017_odBoxOk 8
      ⟨20133, 20645, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_73 :
    pcp017_odBoxOk 8
      ⟨20645, 21157, 1024, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_74 :
    pcp017_odBoxOk 8
      ⟨21157, 21669, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_75 :
    pcp017_odBoxOk 8
      ⟨21669, 22181, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_76 :
    pcp017_odBoxOk 8
      ⟨22181, 22693, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_77 :
    pcp017_odBoxOk 8
      ⟨22693, 23205, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_78 :
    pcp017_odBoxOk 8
      ⟨23205, 23717, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_79 :
    pcp017_odBoxOk 8
      ⟨23717, 24229, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_80 :
    pcp017_odBoxOk 8
      ⟨24229, 24741, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_81 :
    pcp017_odBoxOk 8
      ⟨24741, 25253, 1024, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_82 :
    pcp017_odBoxOk 8
      ⟨25253, 25765, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_83 :
    pcp017_odBoxOk 8
      ⟨25765, 26277, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_84 :
    pcp017_odBoxOk 8
      ⟨26277, 26789, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_85 :
    pcp017_odBoxOk 8
      ⟨26789, 27301, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_86 :
    pcp017_odBoxOk 8
      ⟨27301, 27813, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_87 :
    pcp017_odBoxOk 8
      ⟨27813, 28325, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_88 :
    pcp017_odBoxOk 8
      ⟨28325, 29349, 1024, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_89 :
    pcp017_odBoxOk 8
      ⟨29349, 30373, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_90 :
    pcp017_odBoxOk 8
      ⟨30373, 31397, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_91 :
    pcp017_odBoxOk 8
      ⟨31397, 32421, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_92 :
    pcp017_odBoxOk 8
      ⟨32421, 33445, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_93 :
    pcp017_odBoxOk 8
      ⟨33445, 34469, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_94 :
    pcp017_odBoxOk 8
      ⟨34469, 35493, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_95 :
    pcp017_odBoxOk 8
      ⟨35493, 36517, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_96 :
    pcp017_odBoxOk 8
      ⟨36517, 37541, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_97 :
    pcp017_odBoxOk 8
      ⟨37541, 38565, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_98 :
    pcp017_odBoxOk 8
      ⟨38565, 39589, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_99 :
    pcp017_odBoxOk 8
      ⟨39589, 40613, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_100 :
    pcp017_odBoxOk 8
      ⟨40613, 41637, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_101 :
    pcp017_odBoxOk 8
      ⟨41637, 42661, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_102 :
    pcp017_odBoxOk 8
      ⟨42661, 43685, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_103 :
    pcp017_odBoxOk 8
      ⟨43685, 44709, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_104 :
    pcp017_odBoxOk 8
      ⟨44709, 45733, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_105 :
    pcp017_odBoxOk 8
      ⟨45733, 47781, 1024, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp017_od8_s1_106 :
    pcp017_odBoxOk 8
      ⟨47781, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp017_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨10503, 10505, 1024, 44, 11, 1, false⟩, ⟨10505, 10509, 1024, 44, 11, 1, false⟩,
   ⟨10509, 10517, 1024, 38, 11, 1, false⟩, ⟨10517, 10533, 1024, 38, 13, 1, false⟩,
   ⟨10533, 10549, 1024, 38, 11, 1, false⟩, ⟨10549, 10565, 1024, 38, 11, 1, false⟩,
   ⟨10565, 10581, 1024, 38, 10, 1, false⟩, ⟨10581, 10597, 1024, 38, 9, 1, false⟩,
   ⟨10597, 10629, 1024, 38, 11, 1, false⟩, ⟨10629, 10661, 1024, 38, 10, 1, false⟩,
   ⟨10661, 10693, 1024, 38, 9, 1, false⟩, ⟨10693, 10725, 1024, 38, 9, 1, false⟩,
   ⟨10725, 10757, 1024, 38, 9, 1, false⟩, ⟨10757, 10789, 1024, 38, 9, 1, false⟩,
   ⟨10789, 10821, 1024, 38, 8, 1, false⟩, ⟨10821, 10853, 1024, 38, 8, 1, false⟩,
   ⟨10853, 10917, 1024, 38, 10, 1, false⟩, ⟨10917, 10981, 1024, 38, 9, 1, false⟩,
   ⟨10981, 11045, 1024, 38, 9, 1, false⟩, ⟨11045, 11109, 1024, 38, 8, 1, false⟩,
   ⟨11109, 11173, 1024, 38, 8, 1, false⟩, ⟨11173, 11237, 1024, 38, 7, 1, false⟩,
   ⟨11237, 11301, 1024, 38, 7, 1, false⟩, ⟨11301, 11365, 1024, 37, 7, 1, false⟩,
   ⟨11365, 11429, 1024, 37, 7, 1, false⟩, ⟨11429, 11493, 1024, 37, 7, 1, false⟩,
   ⟨11493, 11557, 1024, 37, 7, 1, false⟩, ⟨11557, 11621, 1024, 37, 7, 1, false⟩,
   ⟨11621, 11685, 1024, 37, 7, 1, false⟩, ⟨11685, 11813, 1024, 37, 9, 1, false⟩,
   ⟨11813, 11941, 1024, 37, 8, 1, false⟩, ⟨11941, 12069, 1024, 37, 7, 1, false⟩,
   ⟨12069, 12197, 1024, 37, 7, 1, false⟩, ⟨12197, 12325, 1024, 37, 7, 1, false⟩,
   ⟨12325, 12453, 1024, 36, 7, 1, false⟩, ⟨12453, 12581, 1024, 36, 7, 1, false⟩,
   ⟨12581, 12709, 1024, 36, 7, 1, false⟩, ⟨12709, 12837, 1024, 36, 7, 1, false⟩,
   ⟨12837, 12965, 1024, 36, 7, 1, false⟩, ⟨12965, 13093, 1024, 36, 6, 1, false⟩,
   ⟨13093, 13221, 1024, 36, 6, 1, false⟩, ⟨13221, 13349, 1024, 36, 6, 1, false⟩,
   ⟨13349, 13477, 1024, 35, 6, 1, false⟩, ⟨13477, 13605, 1024, 35, 6, 1, false⟩,
   ⟨13605, 13733, 1024, 35, 6, 1, false⟩, ⟨13733, 13861, 1024, 35, 5, 1, false⟩,
   ⟨13861, 13989, 1024, 35, 5, 1, false⟩, ⟨13989, 14117, 1024, 35, 5, 1, false⟩,
   ⟨14117, 14245, 1024, 35, 5, 1, false⟩, ⟨14245, 14373, 1024, 35, 5, 1, false⟩,
   ⟨14373, 14501, 1024, 34, 5, 1, false⟩, ⟨14501, 14757, 1024, 34, 8, 1, false⟩,
   ⟨14757, 15013, 1024, 34, 7, 1, false⟩, ⟨15013, 15269, 1024, 34, 7, 1, false⟩,
   ⟨15269, 15525, 1024, 34, 7, 1, false⟩, ⟨15525, 15781, 1024, 33, 6, 1, false⟩,
   ⟨15781, 16037, 1024, 33, 6, 1, false⟩, ⟨16037, 16293, 1024, 33, 6, 1, false⟩,
   ⟨16293, 16549, 1024, 33, 5, 1, false⟩, ⟨16549, 16805, 1024, 32, 5, 1, false⟩]
def pcp017_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨16805, 17061, 1024, 32, 5, 1, false⟩, ⟨17061, 17317, 1024, 32, 5, 1, false⟩,
   ⟨17317, 17573, 1024, 32, 5, 1, false⟩, ⟨17573, 17829, 1024, 31, 5, 1, false⟩,
   ⟨17829, 18085, 1024, 31, 5, 1, false⟩, ⟨18085, 18341, 1024, 31, 5, 1, false⟩,
   ⟨18341, 18597, 1024, 31, 5, 1, false⟩, ⟨18597, 18853, 1024, 30, 5, 1, false⟩,
   ⟨18853, 19109, 1024, 30, 5, 1, false⟩, ⟨19109, 19365, 1024, 30, 5, 1, false⟩,
   ⟨19365, 19621, 1024, 30, 5, 1, false⟩, ⟨19621, 20133, 1024, 29, 7, 1, false⟩,
   ⟨20133, 20645, 1024, 29, 6, 1, false⟩, ⟨20645, 21157, 1024, 28, 6, 1, false⟩,
   ⟨21157, 21669, 1024, 28, 5, 1, false⟩, ⟨21669, 22181, 1024, 27, 5, 1, false⟩,
   ⟨22181, 22693, 1024, 27, 5, 1, false⟩, ⟨22693, 23205, 1024, 26, 5, 1, false⟩,
   ⟨23205, 23717, 1024, 26, 5, 1, false⟩, ⟨23717, 24229, 1024, 25, 5, 1, false⟩,
   ⟨24229, 24741, 1024, 25, 5, 1, false⟩, ⟨24741, 25253, 1024, 24, 5, 1, false⟩,
   ⟨25253, 25765, 1024, 24, 7, 0, false⟩, ⟨25765, 26277, 1024, 23, 5, 0, false⟩,
   ⟨26277, 26789, 1024, 23, 5, 0, false⟩, ⟨26789, 27301, 1024, 22, 5, 0, false⟩,
   ⟨27301, 27813, 1024, 22, 5, 0, false⟩, ⟨27813, 28325, 1024, 21, 5, 0, false⟩,
   ⟨28325, 29349, 1024, 21, 7, 1, false⟩, ⟨29349, 30373, 1024, 20, 6, 1, false⟩,
   ⟨30373, 31397, 1024, 19, 5, 1, false⟩, ⟨31397, 32421, 1024, 18, 6, 0, false⟩,
   ⟨32421, 33445, 1024, 17, 5, 0, false⟩, ⟨33445, 34469, 1024, 16, 5, 0, false⟩,
   ⟨34469, 35493, 1024, 15, 5, 0, false⟩, ⟨35493, 36517, 1024, 14, 5, 0, false⟩,
   ⟨36517, 37541, 1024, 13, 5, 0, false⟩, ⟨37541, 38565, 1024, 12, 5, 0, false⟩,
   ⟨38565, 39589, 1024, 11, 5, 0, false⟩, ⟨39589, 40613, 1024, 10, 5, 0, false⟩,
   ⟨40613, 41637, 1024, 9, 4, 0, false⟩, ⟨41637, 42661, 1024, 8, 4, 0, false⟩,
   ⟨42661, 43685, 1024, 7, 4, 0, false⟩, ⟨43685, 44709, 1024, 6, 4, 0, false⟩,
   ⟨44709, 45733, 1024, 5, 4, 0, false⟩, ⟨45733, 47781, 1024, 4, 4, 1, false⟩,
   ⟨47781, 49152, 1024, 2, 2, 0, false⟩]
def pcp017_od8_s1_boxes : List OddFastBox :=
  pcp017_od8_s1_boxes_c0 ++ pcp017_od8_s1_boxes_c1
private theorem pcp017_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 8 48 1 49152 1024
      16805 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 8 48 1 49152 1024
      10503 1024 (pcp017_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_59 <|
  hr
private theorem pcp017_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 8 48 1 49152 1024
      16805 1024 pcp017_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp017_od8_s1_106 <|
  checkOddSegFast_nil (by decide)
theorem pcp017_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp017_pPos pcp017_pNeg pcp017_pPosCol pcp017_pNegCol
      10340 10368 27670 27745 20000 8 48 1 49152 1024
      10503 1024 pcp017_od8_s1_boxes = true :=
  pcp017_od8_s1_ok_s0 <|
  pcp017_od8_s1_ok_last

theorem pcp017_od8_s1 :
    OnRect 10340 10368 27670 27745 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp017_alpha 48 1 8
        10503 1024 49152 1024) :=
  pcp017_oddSeg 8 10503 1024 (by decide) 49152 1024 (by decide)
    pcp017_od8_s1_boxes rfl pcp017_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
