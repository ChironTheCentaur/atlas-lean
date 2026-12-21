/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP010Core

/-!
# Parent Odd Continuum Chunk 6 for `[517/1000,5177/10000]x[5593/4000,1399/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp010_od6_s0_0 :
    pcp010_odBoxOk 6
      ⟨112, 113, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_1 :
    pcp010_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_2 :
    pcp010_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_3 :
    pcp010_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_4 :
    pcp010_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_5 :
    pcp010_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_6 :
    pcp010_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_7 :
    pcp010_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_8 :
    pcp010_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_9 :
    pcp010_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_10 :
    pcp010_odBoxOk 6
      ⟨244, 245, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_11 :
    pcp010_odBoxOk 6
      ⟨245, 246, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_12 :
    pcp010_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_13 :
    pcp010_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_14 :
    pcp010_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_15 :
    pcp010_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_16 :
    pcp010_odBoxOk 6
      ⟨250, 251, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_17 :
    pcp010_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_18 :
    pcp010_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_19 :
    pcp010_odBoxOk 6
      ⟨504, 505, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_20 :
    pcp010_odBoxOk 6
      ⟨505, 506, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_21 :
    pcp010_odBoxOk 6
      ⟨1012, 1013, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_22 :
    pcp010_odBoxOk 6
      ⟨1013, 1014, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_23 :
    pcp010_odBoxOk 6
      ⟨1014, 1015, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_24 :
    pcp010_odBoxOk 6
      ⟨1015, 1016, 128, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_25 :
    pcp010_odBoxOk 6
      ⟨2032, 2033, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_26 :
    pcp010_odBoxOk 6
      ⟨4066, 4067, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s0_27 :
    pcp010_odBoxOk 6
      ⟨8134, 8135, 1024, 47, 16, 1, false⟩ = true := by
  decide +kernel
def pcp010_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 12, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩,
   ⟨114, 115, 16, 41, 9, 1, true⟩, ⟨115, 116, 16, 41, 9, 1, true⟩, ⟨116, 117, 16, 41, 9, 1, true⟩,
   ⟨117, 118, 16, 41, 9, 1, true⟩, ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨121, 122, 16, 41, 11, 1, false⟩,
   ⟨244, 245, 32, 41, 9, 1, false⟩, ⟨245, 246, 32, 41, 9, 1, false⟩,
   ⟨246, 247, 32, 41, 10, 1, false⟩, ⟨247, 248, 32, 41, 10, 1, false⟩,
   ⟨248, 249, 32, 41, 11, 1, false⟩, ⟨249, 250, 32, 41, 11, 1, false⟩,
   ⟨250, 251, 32, 41, 12, 1, false⟩, ⟨502, 503, 64, 41, 11, 1, false⟩,
   ⟨503, 504, 64, 41, 11, 1, false⟩, ⟨504, 505, 64, 41, 12, 1, false⟩,
   ⟨505, 506, 64, 41, 13, 1, false⟩, ⟨1012, 1013, 128, 41, 12, 1, false⟩,
   ⟨1013, 1014, 128, 41, 13, 1, false⟩, ⟨1014, 1015, 128, 41, 13, 1, false⟩,
   ⟨1015, 1016, 128, 41, 15, 1, false⟩, ⟨2032, 2033, 256, 47, 15, 1, false⟩,
   ⟨4066, 4067, 512, 47, 15, 1, false⟩, ⟨8134, 8135, 1024, 47, 16, 1, false⟩]
theorem pcp010_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 6 48 1 8135 1024 112 16 pcp010_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s0_27 <|
  checkOddSegFast_nil (by decide)

theorem pcp010_od6_s0 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 6
        112 16 8135 1024) :=
  pcp010_oddSeg 6 112 16 (by decide) 8135 1024 (by decide)
    pcp010_od6_s0_boxes rfl pcp010_od6_s0_ok

theorem pcp010_od6_s1_0 :
    pcp010_odBoxOk 6
      ⟨8151, 8153, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_1 :
    pcp010_odBoxOk 6
      ⟨8153, 8157, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_2 :
    pcp010_odBoxOk 6
      ⟨8157, 8165, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_3 :
    pcp010_odBoxOk 6
      ⟨8165, 8173, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_4 :
    pcp010_odBoxOk 6
      ⟨8173, 8181, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_5 :
    pcp010_odBoxOk 6
      ⟨8181, 8197, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_6 :
    pcp010_odBoxOk 6
      ⟨8197, 8213, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_7 :
    pcp010_odBoxOk 6
      ⟨8213, 8229, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_8 :
    pcp010_odBoxOk 6
      ⟨8229, 8245, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_9 :
    pcp010_odBoxOk 6
      ⟨8245, 8277, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_10 :
    pcp010_odBoxOk 6
      ⟨8277, 8309, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_11 :
    pcp010_odBoxOk 6
      ⟨8309, 8341, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_12 :
    pcp010_odBoxOk 6
      ⟨8341, 8373, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_13 :
    pcp010_odBoxOk 6
      ⟨8373, 8405, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_14 :
    pcp010_odBoxOk 6
      ⟨8405, 8469, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_15 :
    pcp010_odBoxOk 6
      ⟨8469, 8533, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_16 :
    pcp010_odBoxOk 6
      ⟨8533, 8597, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_17 :
    pcp010_odBoxOk 6
      ⟨8597, 8661, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_18 :
    pcp010_odBoxOk 6
      ⟨8661, 8725, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_19 :
    pcp010_odBoxOk 6
      ⟨8725, 8789, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_20 :
    pcp010_odBoxOk 6
      ⟨8789, 8853, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_21 :
    pcp010_odBoxOk 6
      ⟨8853, 8917, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_22 :
    pcp010_odBoxOk 6
      ⟨8917, 8981, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_23 :
    pcp010_odBoxOk 6
      ⟨8981, 9045, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_24 :
    pcp010_odBoxOk 6
      ⟨9045, 9109, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_25 :
    pcp010_odBoxOk 6
      ⟨9109, 9237, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_26 :
    pcp010_odBoxOk 6
      ⟨9237, 9365, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_27 :
    pcp010_odBoxOk 6
      ⟨9365, 9493, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_28 :
    pcp010_odBoxOk 6
      ⟨9493, 9621, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_29 :
    pcp010_odBoxOk 6
      ⟨9621, 9749, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_30 :
    pcp010_odBoxOk 6
      ⟨9749, 9877, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_31 :
    pcp010_odBoxOk 6
      ⟨9877, 10005, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_32 :
    pcp010_odBoxOk 6
      ⟨10005, 10133, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_33 :
    pcp010_odBoxOk 6
      ⟨10133, 10261, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_34 :
    pcp010_odBoxOk 6
      ⟨10261, 10389, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_35 :
    pcp010_odBoxOk 6
      ⟨10389, 10517, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_36 :
    pcp010_odBoxOk 6
      ⟨10517, 10645, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_37 :
    pcp010_odBoxOk 6
      ⟨10645, 10773, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_38 :
    pcp010_odBoxOk 6
      ⟨10773, 10901, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_39 :
    pcp010_odBoxOk 6
      ⟨10901, 11029, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_40 :
    pcp010_odBoxOk 6
      ⟨11029, 11093, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_41 :
    pcp010_odBoxOk 6
      ⟨11093, 11157, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_42 :
    pcp010_odBoxOk 6
      ⟨11157, 11221, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_43 :
    pcp010_odBoxOk 6
      ⟨11221, 11285, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_44 :
    pcp010_odBoxOk 6
      ⟨11285, 11349, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_45 :
    pcp010_odBoxOk 6
      ⟨11349, 11413, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_46 :
    pcp010_odBoxOk 6
      ⟨11413, 11477, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_47 :
    pcp010_odBoxOk 6
      ⟨11477, 11541, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_48 :
    pcp010_odBoxOk 6
      ⟨11541, 11605, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_49 :
    pcp010_odBoxOk 6
      ⟨11605, 11669, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_50 :
    pcp010_odBoxOk 6
      ⟨11669, 11733, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_51 :
    pcp010_odBoxOk 6
      ⟨11733, 11797, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_52 :
    pcp010_odBoxOk 6
      ⟨11797, 11861, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_53 :
    pcp010_odBoxOk 6
      ⟨11861, 11925, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_54 :
    pcp010_odBoxOk 6
      ⟨11925, 11957, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_55 :
    pcp010_odBoxOk 6
      ⟨11957, 11989, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_56 :
    pcp010_odBoxOk 6
      ⟨11989, 12021, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_57 :
    pcp010_odBoxOk 6
      ⟨12021, 12053, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_58 :
    pcp010_odBoxOk 6
      ⟨12053, 12085, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_59 :
    pcp010_odBoxOk 6
      ⟨12085, 12117, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_60 :
    pcp010_odBoxOk 6
      ⟨12117, 12149, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_61 :
    pcp010_odBoxOk 6
      ⟨12149, 12181, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_62 :
    pcp010_odBoxOk 6
      ⟨12181, 12197, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_63 :
    pcp010_odBoxOk 6
      ⟨12197, 12213, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_64 :
    pcp010_odBoxOk 6
      ⟨12213, 12229, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_65 :
    pcp010_odBoxOk 6
      ⟨12229, 12245, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_66 :
    pcp010_odBoxOk 6
      ⟨12245, 12261, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_67 :
    pcp010_odBoxOk 6
      ⟨12261, 12277, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_68 :
    pcp010_odBoxOk 6
      ⟨12277, 12293, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_69 :
    pcp010_odBoxOk 6
      ⟨12293, 12309, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_70 :
    pcp010_odBoxOk 6
      ⟨12309, 12325, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_71 :
    pcp010_odBoxOk 6
      ⟨12325, 12341, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_72 :
    pcp010_odBoxOk 6
      ⟨12341, 12357, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_73 :
    pcp010_odBoxOk 6
      ⟨12357, 12373, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_74 :
    pcp010_odBoxOk 6
      ⟨12373, 12389, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_75 :
    pcp010_odBoxOk 6
      ⟨12389, 12421, 1024, 36, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_76 :
    pcp010_odBoxOk 6
      ⟨12421, 12453, 1024, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_77 :
    pcp010_odBoxOk 6
      ⟨12453, 12485, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_78 :
    pcp010_odBoxOk 6
      ⟨12485, 12517, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_79 :
    pcp010_odBoxOk 6
      ⟨12517, 12549, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_80 :
    pcp010_odBoxOk 6
      ⟨12549, 12581, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_81 :
    pcp010_odBoxOk 6
      ⟨12581, 12613, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_82 :
    pcp010_odBoxOk 6
      ⟨12613, 12677, 1024, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_83 :
    pcp010_odBoxOk 6
      ⟨12677, 12741, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_84 :
    pcp010_odBoxOk 6
      ⟨12741, 12805, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_85 :
    pcp010_odBoxOk 6
      ⟨12805, 12869, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_86 :
    pcp010_odBoxOk 6
      ⟨12869, 12933, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_87 :
    pcp010_odBoxOk 6
      ⟨12933, 12997, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_88 :
    pcp010_odBoxOk 6
      ⟨12997, 13061, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_89 :
    pcp010_odBoxOk 6
      ⟨13061, 13125, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_90 :
    pcp010_odBoxOk 6
      ⟨13125, 13189, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_91 :
    pcp010_odBoxOk 6
      ⟨13189, 13317, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_92 :
    pcp010_odBoxOk 6
      ⟨13317, 13445, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_93 :
    pcp010_odBoxOk 6
      ⟨13445, 13573, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_94 :
    pcp010_odBoxOk 6
      ⟨13573, 13701, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_95 :
    pcp010_odBoxOk 6
      ⟨13701, 13829, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_96 :
    pcp010_odBoxOk 6
      ⟨13829, 13957, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_97 :
    pcp010_odBoxOk 6
      ⟨13957, 14085, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_98 :
    pcp010_odBoxOk 6
      ⟨14085, 14213, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_99 :
    pcp010_odBoxOk 6
      ⟨14213, 14341, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_100 :
    pcp010_odBoxOk 6
      ⟨14341, 14469, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_101 :
    pcp010_odBoxOk 6
      ⟨14469, 14597, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_102 :
    pcp010_odBoxOk 6
      ⟨14597, 14853, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_103 :
    pcp010_odBoxOk 6
      ⟨14853, 15109, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_104 :
    pcp010_odBoxOk 6
      ⟨15109, 15365, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_105 :
    pcp010_odBoxOk 6
      ⟨15365, 15621, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_106 :
    pcp010_odBoxOk 6
      ⟨15621, 15877, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_107 :
    pcp010_odBoxOk 6
      ⟨15877, 16133, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_108 :
    pcp010_odBoxOk 6
      ⟨16133, 16389, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_109 :
    pcp010_odBoxOk 6
      ⟨16389, 16645, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_110 :
    pcp010_odBoxOk 6
      ⟨16645, 16901, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_111 :
    pcp010_odBoxOk 6
      ⟨16901, 17157, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_112 :
    pcp010_odBoxOk 6
      ⟨17157, 17413, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_113 :
    pcp010_odBoxOk 6
      ⟨17413, 17669, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_114 :
    pcp010_odBoxOk 6
      ⟨17669, 17925, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_115 :
    pcp010_odBoxOk 6
      ⟨17925, 18437, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_116 :
    pcp010_odBoxOk 6
      ⟨18437, 18949, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_117 :
    pcp010_odBoxOk 6
      ⟨18949, 19461, 1024, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_118 :
    pcp010_odBoxOk 6
      ⟨19461, 19973, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_119 :
    pcp010_odBoxOk 6
      ⟨19973, 20485, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_120 :
    pcp010_odBoxOk 6
      ⟨20485, 20997, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_121 :
    pcp010_odBoxOk 6
      ⟨20997, 21509, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_122 :
    pcp010_odBoxOk 6
      ⟨21509, 22021, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_123 :
    pcp010_odBoxOk 6
      ⟨22021, 22533, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_124 :
    pcp010_odBoxOk 6
      ⟨22533, 23045, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_125 :
    pcp010_odBoxOk 6
      ⟨23045, 23557, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_126 :
    pcp010_odBoxOk 6
      ⟨23557, 24069, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_127 :
    pcp010_odBoxOk 6
      ⟨24069, 24581, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_128 :
    pcp010_odBoxOk 6
      ⟨24581, 25093, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_129 :
    pcp010_odBoxOk 6
      ⟨25093, 25605, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_130 :
    pcp010_odBoxOk 6
      ⟨25605, 26629, 1024, 23, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_131 :
    pcp010_odBoxOk 6
      ⟨26629, 27653, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_132 :
    pcp010_odBoxOk 6
      ⟨27653, 28677, 1024, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_133 :
    pcp010_odBoxOk 6
      ⟨28677, 29701, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_134 :
    pcp010_odBoxOk 6
      ⟨29701, 30725, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_135 :
    pcp010_odBoxOk 6
      ⟨30725, 31749, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_136 :
    pcp010_odBoxOk 6
      ⟨31749, 32773, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_137 :
    pcp010_odBoxOk 6
      ⟨32773, 33797, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_138 :
    pcp010_odBoxOk 6
      ⟨33797, 34821, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_139 :
    pcp010_odBoxOk 6
      ⟨34821, 35845, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_140 :
    pcp010_odBoxOk 6
      ⟨35845, 36869, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_141 :
    pcp010_odBoxOk 6
      ⟨36869, 37893, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_142 :
    pcp010_odBoxOk 6
      ⟨37893, 38917, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_143 :
    pcp010_odBoxOk 6
      ⟨38917, 39941, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_144 :
    pcp010_odBoxOk 6
      ⟨39941, 40965, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_145 :
    pcp010_odBoxOk 6
      ⟨40965, 41989, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_146 :
    pcp010_odBoxOk 6
      ⟨41989, 43013, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_147 :
    pcp010_odBoxOk 6
      ⟨43013, 45061, 1024, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_148 :
    pcp010_odBoxOk 6
      ⟨90122, 94213, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp010_od6_s1_149 :
    pcp010_odBoxOk 6
      ⟨94213, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp010_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨8151, 8153, 1024, 47, 14, 1, false⟩, ⟨8153, 8157, 1024, 47, 14, 1, false⟩,
   ⟨8157, 8165, 1024, 41, 14, 1, false⟩, ⟨8165, 8173, 1024, 41, 13, 1, false⟩,
   ⟨8173, 8181, 1024, 41, 12, 1, false⟩, ⟨8181, 8197, 1024, 41, 13, 1, false⟩,
   ⟨8197, 8213, 1024, 40, 12, 1, false⟩, ⟨8213, 8229, 1024, 40, 11, 1, false⟩,
   ⟨8229, 8245, 1024, 40, 11, 1, false⟩, ⟨8245, 8277, 1024, 40, 12, 1, false⟩,
   ⟨8277, 8309, 1024, 40, 11, 1, false⟩, ⟨8309, 8341, 1024, 40, 10, 1, false⟩,
   ⟨8341, 8373, 1024, 40, 10, 1, false⟩, ⟨8373, 8405, 1024, 40, 9, 1, false⟩,
   ⟨8405, 8469, 1024, 40, 13, 1, false⟩, ⟨8469, 8533, 1024, 40, 10, 1, false⟩,
   ⟨8533, 8597, 1024, 40, 9, 1, false⟩, ⟨8597, 8661, 1024, 40, 9, 1, false⟩,
   ⟨8661, 8725, 1024, 40, 9, 1, false⟩, ⟨8725, 8789, 1024, 40, 8, 1, false⟩,
   ⟨8789, 8853, 1024, 40, 8, 1, false⟩, ⟨8853, 8917, 1024, 40, 8, 1, false⟩,
   ⟨8917, 8981, 1024, 40, 8, 1, false⟩, ⟨8981, 9045, 1024, 40, 8, 1, false⟩,
   ⟨9045, 9109, 1024, 40, 7, 1, false⟩, ⟨9109, 9237, 1024, 40, 10, 1, false⟩,
   ⟨9237, 9365, 1024, 39, 9, 1, false⟩, ⟨9365, 9493, 1024, 39, 9, 1, false⟩,
   ⟨9493, 9621, 1024, 39, 9, 1, false⟩, ⟨9621, 9749, 1024, 39, 8, 1, false⟩,
   ⟨9749, 9877, 1024, 39, 8, 1, false⟩, ⟨9877, 10005, 1024, 39, 8, 1, false⟩,
   ⟨10005, 10133, 1024, 39, 8, 1, false⟩, ⟨10133, 10261, 1024, 39, 8, 1, false⟩,
   ⟨10261, 10389, 1024, 38, 8, 1, false⟩, ⟨10389, 10517, 1024, 38, 8, 1, false⟩,
   ⟨10517, 10645, 1024, 38, 8, 1, false⟩, ⟨10645, 10773, 1024, 38, 8, 1, false⟩,
   ⟨10773, 10901, 1024, 38, 9, 1, false⟩, ⟨10901, 11029, 1024, 38, 9, 1, false⟩,
   ⟨11029, 11093, 1024, 38, 7, 1, false⟩, ⟨11093, 11157, 1024, 38, 7, 1, false⟩,
   ⟨11157, 11221, 1024, 38, 7, 1, false⟩, ⟨11221, 11285, 1024, 38, 7, 1, false⟩,
   ⟨11285, 11349, 1024, 37, 7, 1, false⟩, ⟨11349, 11413, 1024, 37, 7, 1, false⟩,
   ⟨11413, 11477, 1024, 37, 7, 1, false⟩, ⟨11477, 11541, 1024, 37, 8, 1, false⟩,
   ⟨11541, 11605, 1024, 37, 8, 1, false⟩, ⟨11605, 11669, 1024, 37, 8, 1, false⟩,
   ⟨11669, 11733, 1024, 37, 9, 1, false⟩, ⟨11733, 11797, 1024, 37, 9, 1, false⟩,
   ⟨11797, 11861, 1024, 37, 9, 1, false⟩, ⟨11861, 11925, 1024, 37, 11, 1, false⟩,
   ⟨11925, 11957, 1024, 37, 8, 1, false⟩, ⟨11957, 11989, 1024, 37, 9, 1, false⟩,
   ⟨11989, 12021, 1024, 37, 9, 1, false⟩, ⟨12021, 12053, 1024, 37, 9, 1, false⟩,
   ⟨12053, 12085, 1024, 37, 9, 1, false⟩, ⟨12085, 12117, 1024, 37, 9, 1, false⟩]
def pcp010_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨12117, 12149, 1024, 37, 10, 1, false⟩, ⟨12149, 12181, 1024, 37, 11, 1, false⟩,
   ⟨12181, 12197, 1024, 37, 9, 1, false⟩, ⟨12197, 12213, 1024, 37, 10, 1, false⟩,
   ⟨12213, 12229, 1024, 37, 10, 1, false⟩, ⟨12229, 12245, 1024, 37, 10, 1, false⟩,
   ⟨12245, 12261, 1024, 37, 11, 1, false⟩, ⟨12261, 12277, 1024, 37, 11, 1, false⟩,
   ⟨12277, 12293, 1024, 37, 11, 1, false⟩, ⟨12293, 12309, 1024, 36, 11, 1, false⟩,
   ⟨12309, 12325, 1024, 36, 11, 1, false⟩, ⟨12325, 12341, 1024, 36, 10, 1, false⟩,
   ⟨12341, 12357, 1024, 36, 10, 1, false⟩, ⟨12357, 12373, 1024, 36, 10, 1, false⟩,
   ⟨12373, 12389, 1024, 36, 9, 1, false⟩, ⟨12389, 12421, 1024, 36, 12, 1, false⟩,
   ⟨12421, 12453, 1024, 36, 10, 1, false⟩, ⟨12453, 12485, 1024, 36, 9, 1, false⟩,
   ⟨12485, 12517, 1024, 36, 9, 1, false⟩, ⟨12517, 12549, 1024, 36, 9, 1, false⟩,
   ⟨12549, 12581, 1024, 36, 9, 1, false⟩, ⟨12581, 12613, 1024, 36, 8, 1, false⟩,
   ⟨12613, 12677, 1024, 36, 11, 1, false⟩, ⟨12677, 12741, 1024, 36, 9, 1, false⟩,
   ⟨12741, 12805, 1024, 36, 9, 1, false⟩, ⟨12805, 12869, 1024, 36, 8, 1, false⟩,
   ⟨12869, 12933, 1024, 36, 8, 1, false⟩, ⟨12933, 12997, 1024, 36, 7, 1, false⟩,
   ⟨12997, 13061, 1024, 36, 7, 1, false⟩, ⟨13061, 13125, 1024, 36, 7, 1, false⟩,
   ⟨13125, 13189, 1024, 36, 7, 1, false⟩, ⟨13189, 13317, 1024, 36, 9, 1, false⟩,
   ⟨13317, 13445, 1024, 35, 8, 1, false⟩, ⟨13445, 13573, 1024, 35, 7, 1, false⟩,
   ⟨13573, 13701, 1024, 35, 7, 1, false⟩, ⟨13701, 13829, 1024, 35, 7, 1, false⟩,
   ⟨13829, 13957, 1024, 35, 7, 1, false⟩, ⟨13957, 14085, 1024, 35, 6, 1, false⟩,
   ⟨14085, 14213, 1024, 35, 6, 1, false⟩, ⟨14213, 14341, 1024, 35, 6, 1, false⟩,
   ⟨14341, 14469, 1024, 34, 6, 1, false⟩, ⟨14469, 14597, 1024, 34, 6, 1, false⟩,
   ⟨14597, 14853, 1024, 34, 8, 1, false⟩, ⟨14853, 15109, 1024, 34, 7, 1, false⟩,
   ⟨15109, 15365, 1024, 34, 7, 1, false⟩, ⟨15365, 15621, 1024, 33, 6, 1, false⟩,
   ⟨15621, 15877, 1024, 33, 6, 1, false⟩, ⟨15877, 16133, 1024, 33, 6, 1, false⟩,
   ⟨16133, 16389, 1024, 33, 5, 1, false⟩, ⟨16389, 16645, 1024, 32, 7, 0, false⟩,
   ⟨16645, 16901, 1024, 32, 6, 0, false⟩, ⟨16901, 17157, 1024, 32, 6, 0, false⟩,
   ⟨17157, 17413, 1024, 32, 5, 0, false⟩, ⟨17413, 17669, 1024, 31, 5, 0, false⟩,
   ⟨17669, 17925, 1024, 31, 5, 0, false⟩, ⟨17925, 18437, 1024, 31, 7, 1, false⟩,
   ⟨18437, 18949, 1024, 30, 6, 1, false⟩, ⟨18949, 19461, 1024, 30, 7, 0, false⟩,
   ⟨19461, 19973, 1024, 29, 6, 0, false⟩, ⟨19973, 20485, 1024, 29, 5, 0, false⟩]
def pcp010_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨20485, 20997, 1024, 28, 5, 0, false⟩, ⟨20997, 21509, 1024, 28, 5, 0, false⟩,
   ⟨21509, 22021, 1024, 27, 5, 0, false⟩, ⟨22021, 22533, 1024, 27, 5, 0, false⟩,
   ⟨22533, 23045, 1024, 26, 5, 0, false⟩, ⟨23045, 23557, 1024, 26, 5, 0, false⟩,
   ⟨23557, 24069, 1024, 25, 5, 0, false⟩, ⟨24069, 24581, 1024, 25, 5, 0, false⟩,
   ⟨24581, 25093, 1024, 24, 5, 0, false⟩, ⟨25093, 25605, 1024, 24, 4, 0, false⟩,
   ⟨25605, 26629, 1024, 23, 7, 1, false⟩, ⟨26629, 27653, 1024, 22, 6, 0, false⟩,
   ⟨27653, 28677, 1024, 21, 6, 0, false⟩, ⟨28677, 29701, 1024, 20, 5, 0, false⟩,
   ⟨29701, 30725, 1024, 19, 5, 0, false⟩, ⟨30725, 31749, 1024, 18, 5, 0, false⟩,
   ⟨31749, 32773, 1024, 17, 5, 0, false⟩, ⟨32773, 33797, 1024, 16, 5, 0, false⟩,
   ⟨33797, 34821, 1024, 15, 5, 0, false⟩, ⟨34821, 35845, 1024, 14, 5, 0, false⟩,
   ⟨35845, 36869, 1024, 13, 5, 0, false⟩, ⟨36869, 37893, 1024, 12, 5, 0, false⟩,
   ⟨37893, 38917, 1024, 11, 4, 0, false⟩, ⟨38917, 39941, 1024, 10, 4, 0, false⟩,
   ⟨39941, 40965, 1024, 9, 4, 0, false⟩, ⟨40965, 41989, 1024, 8, 4, 0, false⟩,
   ⟨41989, 43013, 1024, 7, 4, 0, false⟩, ⟨43013, 45061, 1024, 6, 6, 0, false⟩,
   ⟨90122, 94213, 2048, 4, 4, 0, false⟩, ⟨94213, 98304, 2048, 2, 2, 0, false⟩]
def pcp010_od6_s1_boxes : List OddFastBox :=
  pcp010_od6_s1_boxes_c0 ++ pcp010_od6_s1_boxes_c1 ++ pcp010_od6_s1_boxes_c2
private theorem pcp010_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 6 48 1 98304 2048
      12117 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 6 48 1 98304 2048
      8151 1024 (pcp010_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_59 <|
  hr
private theorem pcp010_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 6 48 1 98304 2048
      20485 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 6 48 1 98304 2048
      12117 1024 (pcp010_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_119 <|
  hr
private theorem pcp010_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 6 48 1 98304 2048
      20485 1024 pcp010_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp010_od6_s1_149 <|
  checkOddSegFast_nil (by decide)
theorem pcp010_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp010_pPos pcp010_pNeg pcp010_pPosCol pcp010_pNegCol
      10340 10354 27965 27980 20000 6 48 1 98304 2048
      8151 1024 pcp010_od6_s1_boxes = true :=
  pcp010_od6_s1_ok_s0 <|
  pcp010_od6_s1_ok_s1 <|
  pcp010_od6_s1_ok_last

theorem pcp010_od6_s1 :
    OnRect 10340 10354 27965 27980 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp010_alpha 48 1 6
        8151 1024 98304 2048) :=
  pcp010_oddSeg 6 8151 1024 (by decide) 98304 2048 (by decide)
    pcp010_od6_s1_boxes rfl pcp010_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
