/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP050Core

/-!
# Parent Odd Continuum Chunk 4 for `[5177/10000,324/625]x[3499/2500,6999/5000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp050_od4_s0_0 :
    pcp050_odBoxOk 4
      ⟨160, 161, 32, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_1 :
    pcp050_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_2 :
    pcp050_odBoxOk 4
      ⟨163, 165, 32, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_3 :
    pcp050_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_4 :
    pcp050_odBoxOk 4
      ⟨169, 173, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_5 :
    pcp050_odBoxOk 4
      ⟨173, 177, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_6 :
    pcp050_odBoxOk 4
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_7 :
    pcp050_odBoxOk 4
      ⟨179, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_8 :
    pcp050_odBoxOk 4
      ⟨181, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_9 :
    pcp050_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_10 :
    pcp050_odBoxOk 4
      ⟨185, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_11 :
    pcp050_odBoxOk 4
      ⟨187, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_12 :
    pcp050_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_13 :
    pcp050_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_14 :
    pcp050_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_15 :
    pcp050_odBoxOk 4
      ⟨192, 193, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_16 :
    pcp050_odBoxOk 4
      ⟨193, 194, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_17 :
    pcp050_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_18 :
    pcp050_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_19 :
    pcp050_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_20 :
    pcp050_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_21 :
    pcp050_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_22 :
    pcp050_odBoxOk 4
      ⟨784, 785, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_23 :
    pcp050_odBoxOk 4
      ⟨1570, 1571, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_24 :
    pcp050_odBoxOk 4
      ⟨3142, 3143, 512, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_25 :
    pcp050_odBoxOk 4
      ⟨3143, 3144, 512, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s0_26 :
    pcp050_odBoxOk 4
      ⟨6288, 6289, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
def pcp050_od4_s0_boxes : List OddFastBox :=
  [⟨160, 161, 32, 43, 13, 1, true⟩, ⟨161, 163, 32, 43, 11, 1, true⟩,
   ⟨163, 165, 32, 43, 9, 1, true⟩, ⟨165, 169, 32, 43, 12, 1, true⟩,
   ⟨169, 173, 32, 43, 11, 1, true⟩, ⟨173, 177, 32, 43, 11, 1, true⟩,
   ⟨177, 179, 32, 43, 10, 1, false⟩, ⟨179, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 183, 32, 43, 10, 1, false⟩, ⟨183, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 187, 32, 43, 11, 1, false⟩, ⟨187, 189, 32, 43, 13, 1, false⟩,
   ⟨189, 190, 32, 43, 10, 1, false⟩, ⟨190, 191, 32, 43, 11, 1, false⟩,
   ⟨191, 192, 32, 43, 11, 1, false⟩, ⟨192, 193, 32, 42, 12, 1, false⟩,
   ⟨193, 194, 32, 42, 13, 1, false⟩, ⟨388, 389, 64, 42, 12, 1, false⟩,
   ⟨389, 390, 64, 42, 12, 1, false⟩, ⟨390, 391, 64, 42, 13, 1, false⟩,
   ⟨782, 783, 128, 42, 13, 1, false⟩, ⟨783, 784, 128, 42, 13, 1, false⟩,
   ⟨784, 785, 128, 42, 15, 1, false⟩, ⟨1570, 1571, 256, 48, 15, 1, false⟩,
   ⟨3142, 3143, 512, 48, 15, 1, false⟩, ⟨3143, 3144, 512, 48, 16, 1, false⟩,
   ⟨6288, 6289, 1024, 48, 17, 1, false⟩]
theorem pcp050_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 4 48 1 6289 1024 160 32 pcp050_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp050_od4_s0 :
    OnRect 5177 5184 13996 13998 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 4
        160 32 6289 1024) :=
  pcp050_oddSeg 4 160 32 (by decide) 6289 1024 (by decide)
    pcp050_od4_s0_boxes rfl pcp050_od4_s0_ok

theorem pcp050_od4_s1_0 :
    pcp050_odBoxOk 4
      ⟨6305, 6307, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_1 :
    pcp050_odBoxOk 4
      ⟨6307, 6311, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_2 :
    pcp050_odBoxOk 4
      ⟨6311, 6319, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_3 :
    pcp050_odBoxOk 4
      ⟨6319, 6335, 1024, 42, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_4 :
    pcp050_odBoxOk 4
      ⟨6335, 6351, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_5 :
    pcp050_odBoxOk 4
      ⟨6351, 6367, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_6 :
    pcp050_odBoxOk 4
      ⟨6367, 6399, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_7 :
    pcp050_odBoxOk 4
      ⟨6399, 6431, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_8 :
    pcp050_odBoxOk 4
      ⟨6431, 6463, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_9 :
    pcp050_odBoxOk 4
      ⟨6463, 6495, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_10 :
    pcp050_odBoxOk 4
      ⟨6495, 6527, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_11 :
    pcp050_odBoxOk 4
      ⟨6527, 6591, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_12 :
    pcp050_odBoxOk 4
      ⟨6591, 6655, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_13 :
    pcp050_odBoxOk 4
      ⟨6655, 6719, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_14 :
    pcp050_odBoxOk 4
      ⟨6719, 6783, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_15 :
    pcp050_odBoxOk 4
      ⟨6783, 6847, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_16 :
    pcp050_odBoxOk 4
      ⟨6847, 6911, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_17 :
    pcp050_odBoxOk 4
      ⟨6911, 6975, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_18 :
    pcp050_odBoxOk 4
      ⟨6975, 7103, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_19 :
    pcp050_odBoxOk 4
      ⟨7103, 7231, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_20 :
    pcp050_odBoxOk 4
      ⟨7231, 7359, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_21 :
    pcp050_odBoxOk 4
      ⟨7359, 7487, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_22 :
    pcp050_odBoxOk 4
      ⟨7487, 7615, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_23 :
    pcp050_odBoxOk 4
      ⟨7615, 7743, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_24 :
    pcp050_odBoxOk 4
      ⟨7743, 7871, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_25 :
    pcp050_odBoxOk 4
      ⟨7871, 7999, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_26 :
    pcp050_odBoxOk 4
      ⟨7999, 8127, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_27 :
    pcp050_odBoxOk 4
      ⟨8127, 8255, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_28 :
    pcp050_odBoxOk 4
      ⟨8255, 8383, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_29 :
    pcp050_odBoxOk 4
      ⟨8383, 8511, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_30 :
    pcp050_odBoxOk 4
      ⟨8511, 8639, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_31 :
    pcp050_odBoxOk 4
      ⟨8639, 8767, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_32 :
    pcp050_odBoxOk 4
      ⟨8767, 8895, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_33 :
    pcp050_odBoxOk 4
      ⟨8895, 9023, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_34 :
    pcp050_odBoxOk 4
      ⟨9023, 9151, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_35 :
    pcp050_odBoxOk 4
      ⟨9151, 9279, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_36 :
    pcp050_odBoxOk 4
      ⟨9279, 9407, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_37 :
    pcp050_odBoxOk 4
      ⟨9407, 9535, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_38 :
    pcp050_odBoxOk 4
      ⟨9535, 9663, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_39 :
    pcp050_odBoxOk 4
      ⟨9663, 9791, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_40 :
    pcp050_odBoxOk 4
      ⟨9791, 9919, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_41 :
    pcp050_odBoxOk 4
      ⟨9919, 10047, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_42 :
    pcp050_odBoxOk 4
      ⟨10047, 10175, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_43 :
    pcp050_odBoxOk 4
      ⟨10175, 10303, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_44 :
    pcp050_odBoxOk 4
      ⟨10303, 10431, 1024, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_45 :
    pcp050_odBoxOk 4
      ⟨10431, 10495, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_46 :
    pcp050_odBoxOk 4
      ⟨10495, 10559, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_47 :
    pcp050_odBoxOk 4
      ⟨10559, 10623, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_48 :
    pcp050_odBoxOk 4
      ⟨10623, 10687, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_49 :
    pcp050_odBoxOk 4
      ⟨10687, 10751, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_50 :
    pcp050_odBoxOk 4
      ⟨10751, 10815, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_51 :
    pcp050_odBoxOk 4
      ⟨10815, 10879, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_52 :
    pcp050_odBoxOk 4
      ⟨10879, 10943, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_53 :
    pcp050_odBoxOk 4
      ⟨10943, 11007, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_54 :
    pcp050_odBoxOk 4
      ⟨11007, 11071, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_55 :
    pcp050_odBoxOk 4
      ⟨11071, 11135, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_56 :
    pcp050_odBoxOk 4
      ⟨11135, 11199, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_57 :
    pcp050_odBoxOk 4
      ⟨11199, 11263, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_58 :
    pcp050_odBoxOk 4
      ⟨11263, 11327, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_59 :
    pcp050_odBoxOk 4
      ⟨11327, 11391, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_60 :
    pcp050_odBoxOk 4
      ⟨11391, 11455, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_61 :
    pcp050_odBoxOk 4
      ⟨11455, 11519, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_62 :
    pcp050_odBoxOk 4
      ⟨11519, 11583, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_63 :
    pcp050_odBoxOk 4
      ⟨11583, 11647, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_64 :
    pcp050_odBoxOk 4
      ⟨11647, 11775, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_65 :
    pcp050_odBoxOk 4
      ⟨11775, 11903, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_66 :
    pcp050_odBoxOk 4
      ⟨11903, 12031, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_67 :
    pcp050_odBoxOk 4
      ⟨12031, 12159, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_68 :
    pcp050_odBoxOk 4
      ⟨12159, 12287, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_69 :
    pcp050_odBoxOk 4
      ⟨12287, 12415, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_70 :
    pcp050_odBoxOk 4
      ⟨12415, 12543, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_71 :
    pcp050_odBoxOk 4
      ⟨12543, 12671, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_72 :
    pcp050_odBoxOk 4
      ⟨12671, 12799, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_73 :
    pcp050_odBoxOk 4
      ⟨12799, 13055, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_74 :
    pcp050_odBoxOk 4
      ⟨13055, 13311, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_75 :
    pcp050_odBoxOk 4
      ⟨13311, 13567, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_76 :
    pcp050_odBoxOk 4
      ⟨13567, 13823, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_77 :
    pcp050_odBoxOk 4
      ⟨13823, 14079, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_78 :
    pcp050_odBoxOk 4
      ⟨14079, 14335, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_79 :
    pcp050_odBoxOk 4
      ⟨14335, 14591, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_80 :
    pcp050_odBoxOk 4
      ⟨14591, 14847, 1024, 34, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_81 :
    pcp050_odBoxOk 4
      ⟨14847, 15103, 1024, 34, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_82 :
    pcp050_odBoxOk 4
      ⟨15103, 15359, 1024, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_83 :
    pcp050_odBoxOk 4
      ⟨15359, 15871, 1024, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_84 :
    pcp050_odBoxOk 4
      ⟨15871, 16383, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_85 :
    pcp050_odBoxOk 4
      ⟨16383, 16895, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_86 :
    pcp050_odBoxOk 4
      ⟨16895, 17407, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_87 :
    pcp050_odBoxOk 4
      ⟨17407, 17919, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_88 :
    pcp050_odBoxOk 4
      ⟨17919, 18431, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_89 :
    pcp050_odBoxOk 4
      ⟨18431, 18943, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_90 :
    pcp050_odBoxOk 4
      ⟨18943, 19455, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_91 :
    pcp050_odBoxOk 4
      ⟨19455, 19967, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_92 :
    pcp050_odBoxOk 4
      ⟨19967, 20479, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_93 :
    pcp050_odBoxOk 4
      ⟨20479, 20991, 1024, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_94 :
    pcp050_odBoxOk 4
      ⟨20991, 21503, 1024, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_95 :
    pcp050_odBoxOk 4
      ⟨21503, 22527, 1024, 28, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_96 :
    pcp050_odBoxOk 4
      ⟨22527, 23551, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_97 :
    pcp050_odBoxOk 4
      ⟨23551, 24575, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_98 :
    pcp050_odBoxOk 4
      ⟨24575, 25599, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_99 :
    pcp050_odBoxOk 4
      ⟨25599, 26623, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_100 :
    pcp050_odBoxOk 4
      ⟨26623, 27647, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_101 :
    pcp050_odBoxOk 4
      ⟨27647, 28671, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_102 :
    pcp050_odBoxOk 4
      ⟨28671, 29695, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_103 :
    pcp050_odBoxOk 4
      ⟨29695, 30719, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_104 :
    pcp050_odBoxOk 4
      ⟨30719, 31743, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_105 :
    pcp050_odBoxOk 4
      ⟨31743, 32767, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_106 :
    pcp050_odBoxOk 4
      ⟨32767, 33791, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_107 :
    pcp050_odBoxOk 4
      ⟨33791, 34815, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_108 :
    pcp050_odBoxOk 4
      ⟨34815, 36863, 1024, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_109 :
    pcp050_odBoxOk 4
      ⟨36863, 38911, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_110 :
    pcp050_odBoxOk 4
      ⟨38911, 40959, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_111 :
    pcp050_odBoxOk 4
      ⟨40959, 43007, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_112 :
    pcp050_odBoxOk 4
      ⟨43007, 45055, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_113 :
    pcp050_odBoxOk 4
      ⟨45055, 47103, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp050_od4_s1_114 :
    pcp050_odBoxOk 4
      ⟨47103, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp050_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6305, 6307, 1024, 48, 13, 1, false⟩, ⟨6307, 6311, 1024, 48, 13, 1, false⟩,
   ⟨6311, 6319, 1024, 42, 13, 1, false⟩, ⟨6319, 6335, 1024, 42, 15, 1, false⟩,
   ⟨6335, 6351, 1024, 42, 13, 1, false⟩, ⟨6351, 6367, 1024, 42, 12, 1, false⟩,
   ⟨6367, 6399, 1024, 42, 14, 1, false⟩, ⟨6399, 6431, 1024, 42, 12, 1, false⟩,
   ⟨6431, 6463, 1024, 42, 11, 1, false⟩, ⟨6463, 6495, 1024, 42, 11, 1, false⟩,
   ⟨6495, 6527, 1024, 42, 10, 1, false⟩, ⟨6527, 6591, 1024, 42, 12, 1, false⟩,
   ⟨6591, 6655, 1024, 42, 11, 1, false⟩, ⟨6655, 6719, 1024, 42, 10, 1, false⟩,
   ⟨6719, 6783, 1024, 42, 9, 1, false⟩, ⟨6783, 6847, 1024, 42, 9, 1, false⟩,
   ⟨6847, 6911, 1024, 42, 9, 1, false⟩, ⟨6911, 6975, 1024, 42, 9, 1, false⟩,
   ⟨6975, 7103, 1024, 42, 11, 1, false⟩, ⟨7103, 7231, 1024, 42, 9, 1, false⟩,
   ⟨7231, 7359, 1024, 41, 9, 1, false⟩, ⟨7359, 7487, 1024, 41, 9, 1, false⟩,
   ⟨7487, 7615, 1024, 41, 8, 1, false⟩, ⟨7615, 7743, 1024, 41, 8, 1, false⟩,
   ⟨7743, 7871, 1024, 41, 8, 1, false⟩, ⟨7871, 7999, 1024, 41, 8, 1, false⟩,
   ⟨7999, 8127, 1024, 41, 8, 1, false⟩, ⟨8127, 8255, 1024, 41, 8, 1, false⟩,
   ⟨8255, 8383, 1024, 40, 7, 1, false⟩, ⟨8383, 8511, 1024, 40, 7, 1, false⟩,
   ⟨8511, 8639, 1024, 40, 7, 1, false⟩, ⟨8639, 8767, 1024, 40, 7, 1, false⟩,
   ⟨8767, 8895, 1024, 40, 7, 1, false⟩, ⟨8895, 9023, 1024, 40, 7, 1, false⟩,
   ⟨9023, 9151, 1024, 40, 7, 1, false⟩, ⟨9151, 9279, 1024, 40, 7, 1, false⟩,
   ⟨9279, 9407, 1024, 39, 7, 1, false⟩, ⟨9407, 9535, 1024, 39, 7, 1, false⟩,
   ⟨9535, 9663, 1024, 39, 8, 1, false⟩, ⟨9663, 9791, 1024, 39, 8, 1, false⟩,
   ⟨9791, 9919, 1024, 39, 8, 1, false⟩, ⟨9919, 10047, 1024, 39, 8, 1, false⟩,
   ⟨10047, 10175, 1024, 39, 9, 1, false⟩, ⟨10175, 10303, 1024, 39, 9, 1, false⟩,
   ⟨10303, 10431, 1024, 38, 10, 1, false⟩, ⟨10431, 10495, 1024, 38, 8, 1, false⟩,
   ⟨10495, 10559, 1024, 38, 8, 1, false⟩, ⟨10559, 10623, 1024, 38, 8, 1, false⟩,
   ⟨10623, 10687, 1024, 38, 8, 1, false⟩, ⟨10687, 10751, 1024, 38, 9, 1, false⟩,
   ⟨10751, 10815, 1024, 38, 9, 1, false⟩, ⟨10815, 10879, 1024, 38, 9, 1, false⟩,
   ⟨10879, 10943, 1024, 38, 9, 1, false⟩, ⟨10943, 11007, 1024, 38, 9, 1, false⟩,
   ⟨11007, 11071, 1024, 38, 9, 1, false⟩, ⟨11071, 11135, 1024, 38, 9, 1, false⟩,
   ⟨11135, 11199, 1024, 38, 9, 1, false⟩, ⟨11199, 11263, 1024, 38, 9, 1, false⟩,
   ⟨11263, 11327, 1024, 38, 9, 1, false⟩, ⟨11327, 11391, 1024, 37, 9, 1, false⟩]
def pcp050_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11391, 11455, 1024, 37, 8, 1, false⟩, ⟨11455, 11519, 1024, 37, 8, 1, false⟩,
   ⟨11519, 11583, 1024, 37, 8, 1, false⟩, ⟨11583, 11647, 1024, 37, 7, 1, false⟩,
   ⟨11647, 11775, 1024, 37, 11, 1, false⟩, ⟨11775, 11903, 1024, 37, 9, 1, false⟩,
   ⟨11903, 12031, 1024, 37, 8, 1, false⟩, ⟨12031, 12159, 1024, 37, 7, 1, false⟩,
   ⟨12159, 12287, 1024, 37, 7, 1, false⟩, ⟨12287, 12415, 1024, 37, 7, 1, false⟩,
   ⟨12415, 12543, 1024, 36, 7, 1, false⟩, ⟨12543, 12671, 1024, 36, 7, 1, false⟩,
   ⟨12671, 12799, 1024, 36, 6, 1, false⟩, ⟨12799, 13055, 1024, 36, 9, 1, false⟩,
   ⟨13055, 13311, 1024, 36, 7, 1, false⟩, ⟨13311, 13567, 1024, 36, 7, 1, false⟩,
   ⟨13567, 13823, 1024, 35, 6, 1, false⟩, ⟨13823, 14079, 1024, 35, 6, 1, false⟩,
   ⟨14079, 14335, 1024, 35, 6, 1, false⟩, ⟨14335, 14591, 1024, 35, 6, 1, false⟩,
   ⟨14591, 14847, 1024, 34, 7, 0, false⟩, ⟨14847, 15103, 1024, 34, 6, 0, false⟩,
   ⟨15103, 15359, 1024, 34, 5, 0, false⟩, ⟨15359, 15871, 1024, 34, 8, 1, false⟩,
   ⟨15871, 16383, 1024, 33, 7, 1, false⟩, ⟨16383, 16895, 1024, 33, 6, 0, false⟩,
   ⟨16895, 17407, 1024, 32, 6, 0, false⟩, ⟨17407, 17919, 1024, 32, 5, 0, false⟩,
   ⟨17919, 18431, 1024, 31, 5, 0, false⟩, ⟨18431, 18943, 1024, 31, 5, 0, false⟩,
   ⟨18943, 19455, 1024, 30, 5, 0, false⟩, ⟨19455, 19967, 1024, 30, 5, 0, false⟩,
   ⟨19967, 20479, 1024, 29, 5, 0, false⟩, ⟨20479, 20991, 1024, 29, 4, 0, false⟩,
   ⟨20991, 21503, 1024, 28, 4, 0, false⟩, ⟨21503, 22527, 1024, 28, 7, 0, false⟩,
   ⟨22527, 23551, 1024, 27, 6, 0, false⟩, ⟨23551, 24575, 1024, 26, 5, 0, false⟩,
   ⟨24575, 25599, 1024, 25, 5, 0, false⟩, ⟨25599, 26623, 1024, 24, 5, 0, false⟩,
   ⟨26623, 27647, 1024, 23, 5, 0, false⟩, ⟨27647, 28671, 1024, 22, 5, 0, false⟩,
   ⟨28671, 29695, 1024, 21, 5, 0, false⟩, ⟨29695, 30719, 1024, 20, 4, 0, false⟩,
   ⟨30719, 31743, 1024, 19, 4, 0, false⟩, ⟨31743, 32767, 1024, 18, 4, 0, false⟩,
   ⟨32767, 33791, 1024, 17, 4, 0, false⟩, ⟨33791, 34815, 1024, 16, 4, 0, false⟩,
   ⟨34815, 36863, 1024, 15, 6, 0, false⟩, ⟨36863, 38911, 1024, 13, 6, 0, false⟩,
   ⟨38911, 40959, 1024, 11, 5, 0, false⟩, ⟨40959, 43007, 1024, 9, 5, 0, false⟩,
   ⟨43007, 45055, 1024, 7, 5, 0, false⟩, ⟨45055, 47103, 1024, 5, 4, 0, false⟩,
   ⟨47103, 49152, 1024, 3, 3, 0, false⟩]
def pcp050_od4_s1_boxes : List OddFastBox :=
  pcp050_od4_s1_boxes_c0 ++ pcp050_od4_s1_boxes_c1
private theorem pcp050_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 4 48 1 49152 1024
      11391 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 4 48 1 49152 1024
      6305 1024 (pcp050_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_59 <|
  hr
private theorem pcp050_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 4 48 1 49152 1024
      11391 1024 pcp050_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp050_od4_s1_114 <|
  checkOddSegFast_nil (by decide)
theorem pcp050_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp050_pPos pcp050_pNeg pcp050_pPosCol pcp050_pNegCol
      5177 5184 13996 13998 10000 4 48 1 49152 1024
      6305 1024 pcp050_od4_s1_boxes = true :=
  pcp050_od4_s1_ok_s0 <|
  pcp050_od4_s1_ok_last

theorem pcp050_od4_s1 :
    OnRect 5177 5184 13996 13998 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp050_alpha 48 1 4
        6305 1024 49152 1024) :=
  pcp050_oddSeg 4 6305 1024 (by decide) 49152 1024 (by decide)
    pcp050_od4_s1_boxes rfl pcp050_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
