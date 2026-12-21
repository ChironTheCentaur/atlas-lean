/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP048Core

/-!
# Parent Odd Continuum Chunk 4 for `[517/1000,324/625]x[133/100,67/50]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp048_od4_s0_0 :
    pcp048_odBoxOk 4
      ⟨80, 81, 16, 43, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_1 :
    pcp048_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_2 :
    pcp048_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_3 :
    pcp048_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_4 :
    pcp048_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_5 :
    pcp048_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_6 :
    pcp048_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_7 :
    pcp048_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_8 :
    pcp048_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_9 :
    pcp048_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_10 :
    pcp048_odBoxOk 4
      ⟨180, 181, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_11 :
    pcp048_odBoxOk 4
      ⟨181, 182, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_12 :
    pcp048_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_13 :
    pcp048_odBoxOk 4
      ⟨183, 184, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_14 :
    pcp048_odBoxOk 4
      ⟨184, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_15 :
    pcp048_odBoxOk 4
      ⟨185, 186, 32, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_16 :
    pcp048_odBoxOk 4
      ⟨372, 373, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_17 :
    pcp048_odBoxOk 4
      ⟨746, 747, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_18 :
    pcp048_odBoxOk 4
      ⟨1494, 1495, 256, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_19 :
    pcp048_odBoxOk 4
      ⟨2990, 2991, 512, 49, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s0_20 :
    pcp048_odBoxOk 4
      ⟨5982, 5983, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
def pcp048_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 13, 1, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 84, 16, 43, 9, 1, true⟩, ⟨84, 85, 16, 43, 9, 1, true⟩, ⟨85, 86, 16, 43, 9, 1, true⟩,
   ⟨86, 87, 16, 43, 9, 1, true⟩, ⟨87, 88, 16, 43, 10, 1, true⟩, ⟨88, 89, 16, 43, 11, 1, false⟩,
   ⟨89, 90, 16, 43, 12, 1, false⟩, ⟨180, 181, 32, 43, 10, 1, false⟩,
   ⟨181, 182, 32, 43, 10, 1, false⟩, ⟨182, 183, 32, 43, 10, 1, false⟩,
   ⟨183, 184, 32, 43, 11, 1, false⟩, ⟨184, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 186, 32, 43, 14, 1, false⟩, ⟨372, 373, 64, 43, 12, 1, false⟩,
   ⟨746, 747, 128, 43, 13, 1, false⟩, ⟨1494, 1495, 256, 49, 13, 1, false⟩,
   ⟨2990, 2991, 512, 49, 14, 1, false⟩, ⟨5982, 5983, 1024, 49, 15, 1, false⟩]
theorem pcp048_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 4 48 1 5983 1024 80 16 pcp048_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp048_od4_s0 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 4
        80 16 5983 1024) :=
  pcp048_oddSeg 4 80 16 (by decide) 5983 1024 (by decide)
    pcp048_od4_s0_boxes rfl pcp048_od4_s0_ok

theorem pcp048_od4_s1_0 :
    pcp048_odBoxOk 4
      ⟨6559, 6561, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_1 :
    pcp048_odBoxOk 4
      ⟨6561, 6565, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_2 :
    pcp048_odBoxOk 4
      ⟨6565, 6573, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_3 :
    pcp048_odBoxOk 4
      ⟨6573, 6589, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_4 :
    pcp048_odBoxOk 4
      ⟨6589, 6621, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_5 :
    pcp048_odBoxOk 4
      ⟨6621, 6653, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_6 :
    pcp048_odBoxOk 4
      ⟨6653, 6685, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_7 :
    pcp048_odBoxOk 4
      ⟨6685, 6717, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_8 :
    pcp048_odBoxOk 4
      ⟨6717, 6749, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_9 :
    pcp048_odBoxOk 4
      ⟨6749, 6781, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_10 :
    pcp048_odBoxOk 4
      ⟨6781, 6845, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_11 :
    pcp048_odBoxOk 4
      ⟨6845, 6909, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_12 :
    pcp048_odBoxOk 4
      ⟨6909, 6973, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_13 :
    pcp048_odBoxOk 4
      ⟨6973, 7037, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_14 :
    pcp048_odBoxOk 4
      ⟨7037, 7101, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_15 :
    pcp048_odBoxOk 4
      ⟨7101, 7165, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_16 :
    pcp048_odBoxOk 4
      ⟨7165, 7229, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_17 :
    pcp048_odBoxOk 4
      ⟨7229, 7293, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_18 :
    pcp048_odBoxOk 4
      ⟨7293, 7357, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_19 :
    pcp048_odBoxOk 4
      ⟨7357, 7421, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_20 :
    pcp048_odBoxOk 4
      ⟨7421, 7485, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_21 :
    pcp048_odBoxOk 4
      ⟨7485, 7549, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_22 :
    pcp048_odBoxOk 4
      ⟨7549, 7613, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_23 :
    pcp048_odBoxOk 4
      ⟨7613, 7677, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_24 :
    pcp048_odBoxOk 4
      ⟨7677, 7741, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_25 :
    pcp048_odBoxOk 4
      ⟨7741, 7805, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_26 :
    pcp048_odBoxOk 4
      ⟨7805, 7869, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_27 :
    pcp048_odBoxOk 4
      ⟨7869, 7997, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_28 :
    pcp048_odBoxOk 4
      ⟨7997, 8125, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_29 :
    pcp048_odBoxOk 4
      ⟨8125, 8253, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_30 :
    pcp048_odBoxOk 4
      ⟨8253, 8381, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_31 :
    pcp048_odBoxOk 4
      ⟨8381, 8509, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_32 :
    pcp048_odBoxOk 4
      ⟨8509, 8637, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_33 :
    pcp048_odBoxOk 4
      ⟨8637, 8765, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_34 :
    pcp048_odBoxOk 4
      ⟨8765, 8893, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_35 :
    pcp048_odBoxOk 4
      ⟨8893, 9021, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_36 :
    pcp048_odBoxOk 4
      ⟨9021, 9149, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_37 :
    pcp048_odBoxOk 4
      ⟨9149, 9277, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_38 :
    pcp048_odBoxOk 4
      ⟨9277, 9405, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_39 :
    pcp048_odBoxOk 4
      ⟨9405, 9533, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_40 :
    pcp048_odBoxOk 4
      ⟨9533, 9661, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_41 :
    pcp048_odBoxOk 4
      ⟨9661, 9789, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_42 :
    pcp048_odBoxOk 4
      ⟨9789, 9917, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_43 :
    pcp048_odBoxOk 4
      ⟨9917, 10045, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_44 :
    pcp048_odBoxOk 4
      ⟨10045, 10173, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_45 :
    pcp048_odBoxOk 4
      ⟨10173, 10301, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_46 :
    pcp048_odBoxOk 4
      ⟨10301, 10429, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_47 :
    pcp048_odBoxOk 4
      ⟨10429, 10557, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_48 :
    pcp048_odBoxOk 4
      ⟨10557, 10685, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_49 :
    pcp048_odBoxOk 4
      ⟨10685, 10813, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_50 :
    pcp048_odBoxOk 4
      ⟨10813, 10941, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_51 :
    pcp048_odBoxOk 4
      ⟨10941, 11069, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_52 :
    pcp048_odBoxOk 4
      ⟨11069, 11197, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_53 :
    pcp048_odBoxOk 4
      ⟨11197, 11325, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_54 :
    pcp048_odBoxOk 4
      ⟨11325, 11453, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_55 :
    pcp048_odBoxOk 4
      ⟨11453, 11581, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_56 :
    pcp048_odBoxOk 4
      ⟨11581, 11709, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_57 :
    pcp048_odBoxOk 4
      ⟨11709, 11837, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_58 :
    pcp048_odBoxOk 4
      ⟨11837, 11965, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_59 :
    pcp048_odBoxOk 4
      ⟨11965, 12093, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_60 :
    pcp048_odBoxOk 4
      ⟨12093, 12221, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_61 :
    pcp048_odBoxOk 4
      ⟨12221, 12349, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_62 :
    pcp048_odBoxOk 4
      ⟨12349, 12477, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_63 :
    pcp048_odBoxOk 4
      ⟨12477, 12605, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_64 :
    pcp048_odBoxOk 4
      ⟨12605, 12733, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_65 :
    pcp048_odBoxOk 4
      ⟨12733, 12861, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_66 :
    pcp048_odBoxOk 4
      ⟨12861, 13117, 1024, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_67 :
    pcp048_odBoxOk 4
      ⟨13117, 13373, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_68 :
    pcp048_odBoxOk 4
      ⟨13373, 13629, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_69 :
    pcp048_odBoxOk 4
      ⟨13629, 13885, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_70 :
    pcp048_odBoxOk 4
      ⟨13885, 14141, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_71 :
    pcp048_odBoxOk 4
      ⟨14141, 14397, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_72 :
    pcp048_odBoxOk 4
      ⟨14397, 14653, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_73 :
    pcp048_odBoxOk 4
      ⟨14653, 14909, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_74 :
    pcp048_odBoxOk 4
      ⟨14909, 15165, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_75 :
    pcp048_odBoxOk 4
      ⟨15165, 15421, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_76 :
    pcp048_odBoxOk 4
      ⟨15421, 15677, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_77 :
    pcp048_odBoxOk 4
      ⟨15677, 15933, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_78 :
    pcp048_odBoxOk 4
      ⟨15933, 16189, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_79 :
    pcp048_odBoxOk 4
      ⟨16189, 16445, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_80 :
    pcp048_odBoxOk 4
      ⟨16445, 16701, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_81 :
    pcp048_odBoxOk 4
      ⟨16701, 16957, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_82 :
    pcp048_odBoxOk 4
      ⟨16957, 17213, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_83 :
    pcp048_odBoxOk 4
      ⟨17213, 17725, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_84 :
    pcp048_odBoxOk 4
      ⟨17725, 18237, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_85 :
    pcp048_odBoxOk 4
      ⟨18237, 18749, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_86 :
    pcp048_odBoxOk 4
      ⟨18749, 19261, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_87 :
    pcp048_odBoxOk 4
      ⟨19261, 19773, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_88 :
    pcp048_odBoxOk 4
      ⟨19773, 20285, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_89 :
    pcp048_odBoxOk 4
      ⟨20285, 20797, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_90 :
    pcp048_odBoxOk 4
      ⟨20797, 21309, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_91 :
    pcp048_odBoxOk 4
      ⟨21309, 21821, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_92 :
    pcp048_odBoxOk 4
      ⟨21821, 22333, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_93 :
    pcp048_odBoxOk 4
      ⟨22333, 22845, 1024, 27, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_94 :
    pcp048_odBoxOk 4
      ⟨22845, 23357, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_95 :
    pcp048_odBoxOk 4
      ⟨23357, 23869, 1024, 26, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_96 :
    pcp048_odBoxOk 4
      ⟨23869, 24381, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_97 :
    pcp048_odBoxOk 4
      ⟨24381, 24893, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_98 :
    pcp048_odBoxOk 4
      ⟨24893, 25917, 1024, 24, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_99 :
    pcp048_odBoxOk 4
      ⟨25917, 26941, 1024, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_100 :
    pcp048_odBoxOk 4
      ⟨26941, 27965, 1024, 22, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_101 :
    pcp048_odBoxOk 4
      ⟨27965, 28989, 1024, 21, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_102 :
    pcp048_odBoxOk 4
      ⟨28989, 30013, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_103 :
    pcp048_odBoxOk 4
      ⟨30013, 31037, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_104 :
    pcp048_odBoxOk 4
      ⟨31037, 32061, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_105 :
    pcp048_odBoxOk 4
      ⟨32061, 33085, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_106 :
    pcp048_odBoxOk 4
      ⟨33085, 34109, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_107 :
    pcp048_odBoxOk 4
      ⟨34109, 35133, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_108 :
    pcp048_odBoxOk 4
      ⟨35133, 36157, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_109 :
    pcp048_odBoxOk 4
      ⟨36157, 37181, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_110 :
    pcp048_odBoxOk 4
      ⟨37181, 38205, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_111 :
    pcp048_odBoxOk 4
      ⟨38205, 39229, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_112 :
    pcp048_odBoxOk 4
      ⟨39229, 41277, 1024, 10, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_113 :
    pcp048_odBoxOk 4
      ⟨41277, 43325, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_114 :
    pcp048_odBoxOk 4
      ⟨43325, 45373, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_115 :
    pcp048_odBoxOk 4
      ⟨90746, 94525, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp048_od4_s1_116 :
    pcp048_odBoxOk 4
      ⟨94525, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp048_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6559, 6561, 1024, 48, 11, 1, false⟩, ⟨6561, 6565, 1024, 48, 11, 1, false⟩,
   ⟨6565, 6573, 1024, 42, 11, 1, false⟩, ⟨6573, 6589, 1024, 42, 11, 1, false⟩,
   ⟨6589, 6621, 1024, 42, 12, 1, false⟩, ⟨6621, 6653, 1024, 42, 11, 1, false⟩,
   ⟨6653, 6685, 1024, 42, 10, 1, false⟩, ⟨6685, 6717, 1024, 42, 10, 1, false⟩,
   ⟨6717, 6749, 1024, 42, 9, 1, false⟩, ⟨6749, 6781, 1024, 42, 9, 1, false⟩,
   ⟨6781, 6845, 1024, 42, 12, 1, false⟩, ⟨6845, 6909, 1024, 42, 10, 1, false⟩,
   ⟨6909, 6973, 1024, 42, 9, 1, false⟩, ⟨6973, 7037, 1024, 42, 9, 1, false⟩,
   ⟨7037, 7101, 1024, 42, 9, 1, false⟩, ⟨7101, 7165, 1024, 42, 9, 1, false⟩,
   ⟨7165, 7229, 1024, 42, 9, 1, false⟩, ⟨7229, 7293, 1024, 41, 8, 1, false⟩,
   ⟨7293, 7357, 1024, 41, 8, 1, false⟩, ⟨7357, 7421, 1024, 41, 8, 1, false⟩,
   ⟨7421, 7485, 1024, 41, 7, 1, false⟩, ⟨7485, 7549, 1024, 41, 7, 1, false⟩,
   ⟨7549, 7613, 1024, 41, 7, 1, false⟩, ⟨7613, 7677, 1024, 41, 7, 1, false⟩,
   ⟨7677, 7741, 1024, 41, 7, 1, false⟩, ⟨7741, 7805, 1024, 41, 7, 1, false⟩,
   ⟨7805, 7869, 1024, 41, 7, 1, false⟩, ⟨7869, 7997, 1024, 41, 11, 1, false⟩,
   ⟨7997, 8125, 1024, 41, 9, 1, false⟩, ⟨8125, 8253, 1024, 41, 9, 1, false⟩,
   ⟨8253, 8381, 1024, 40, 9, 1, false⟩, ⟨8381, 8509, 1024, 40, 9, 1, false⟩,
   ⟨8509, 8637, 1024, 40, 8, 1, false⟩, ⟨8637, 8765, 1024, 40, 8, 1, false⟩,
   ⟨8765, 8893, 1024, 40, 7, 1, false⟩, ⟨8893, 9021, 1024, 40, 7, 1, false⟩,
   ⟨9021, 9149, 1024, 40, 7, 1, false⟩, ⟨9149, 9277, 1024, 40, 7, 1, false⟩,
   ⟨9277, 9405, 1024, 39, 7, 1, false⟩, ⟨9405, 9533, 1024, 39, 7, 1, false⟩,
   ⟨9533, 9661, 1024, 39, 7, 1, false⟩, ⟨9661, 9789, 1024, 39, 7, 1, false⟩,
   ⟨9789, 9917, 1024, 39, 7, 1, false⟩, ⟨9917, 10045, 1024, 39, 7, 1, false⟩,
   ⟨10045, 10173, 1024, 39, 7, 1, false⟩, ⟨10173, 10301, 1024, 39, 7, 1, false⟩,
   ⟨10301, 10429, 1024, 38, 7, 1, false⟩, ⟨10429, 10557, 1024, 38, 7, 1, false⟩,
   ⟨10557, 10685, 1024, 38, 7, 1, false⟩, ⟨10685, 10813, 1024, 38, 7, 1, false⟩,
   ⟨10813, 10941, 1024, 38, 7, 1, false⟩, ⟨10941, 11069, 1024, 38, 7, 1, false⟩,
   ⟨11069, 11197, 1024, 38, 7, 1, false⟩, ⟨11197, 11325, 1024, 38, 7, 1, false⟩,
   ⟨11325, 11453, 1024, 37, 7, 1, false⟩, ⟨11453, 11581, 1024, 37, 6, 1, false⟩,
   ⟨11581, 11709, 1024, 37, 6, 1, false⟩, ⟨11709, 11837, 1024, 37, 6, 1, false⟩,
   ⟨11837, 11965, 1024, 37, 6, 1, false⟩, ⟨11965, 12093, 1024, 37, 5, 1, false⟩]
def pcp048_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨12093, 12221, 1024, 37, 5, 1, false⟩, ⟨12221, 12349, 1024, 37, 5, 1, false⟩,
   ⟨12349, 12477, 1024, 36, 5, 1, false⟩, ⟨12477, 12605, 1024, 36, 5, 1, false⟩,
   ⟨12605, 12733, 1024, 36, 5, 1, false⟩, ⟨12733, 12861, 1024, 36, 5, 1, false⟩,
   ⟨12861, 13117, 1024, 36, 8, 1, false⟩, ⟨13117, 13373, 1024, 36, 7, 1, false⟩,
   ⟨13373, 13629, 1024, 35, 7, 1, false⟩, ⟨13629, 13885, 1024, 35, 7, 1, false⟩,
   ⟨13885, 14141, 1024, 35, 6, 1, false⟩, ⟨14141, 14397, 1024, 35, 5, 1, false⟩,
   ⟨14397, 14653, 1024, 34, 5, 1, false⟩, ⟨14653, 14909, 1024, 34, 5, 1, false⟩,
   ⟨14909, 15165, 1024, 34, 5, 1, false⟩, ⟨15165, 15421, 1024, 34, 5, 1, false⟩,
   ⟨15421, 15677, 1024, 33, 5, 1, false⟩, ⟨15677, 15933, 1024, 33, 5, 1, false⟩,
   ⟨15933, 16189, 1024, 33, 5, 1, false⟩, ⟨16189, 16445, 1024, 33, 5, 1, false⟩,
   ⟨16445, 16701, 1024, 32, 5, 1, false⟩, ⟨16701, 16957, 1024, 32, 5, 1, false⟩,
   ⟨16957, 17213, 1024, 32, 5, 1, false⟩, ⟨17213, 17725, 1024, 32, 7, 1, false⟩,
   ⟨17725, 18237, 1024, 31, 6, 1, false⟩, ⟨18237, 18749, 1024, 31, 5, 1, false⟩,
   ⟨18749, 19261, 1024, 30, 5, 1, false⟩, ⟨19261, 19773, 1024, 30, 5, 1, false⟩,
   ⟨19773, 20285, 1024, 29, 5, 1, false⟩, ⟨20285, 20797, 1024, 29, 5, 1, false⟩,
   ⟨20797, 21309, 1024, 28, 5, 1, false⟩, ⟨21309, 21821, 1024, 28, 5, 1, false⟩,
   ⟨21821, 22333, 1024, 27, 5, 1, false⟩, ⟨22333, 22845, 1024, 27, 4, 1, false⟩,
   ⟨22845, 23357, 1024, 26, 4, 1, false⟩, ⟨23357, 23869, 1024, 26, 4, 1, false⟩,
   ⟨23869, 24381, 1024, 25, 5, 0, false⟩, ⟨24381, 24893, 1024, 25, 5, 0, false⟩,
   ⟨24893, 25917, 1024, 24, 6, 1, false⟩, ⟨25917, 26941, 1024, 23, 5, 1, false⟩,
   ⟨26941, 27965, 1024, 22, 5, 1, false⟩, ⟨27965, 28989, 1024, 21, 7, 0, false⟩,
   ⟨28989, 30013, 1024, 20, 5, 0, false⟩, ⟨30013, 31037, 1024, 19, 5, 0, false⟩,
   ⟨31037, 32061, 1024, 18, 5, 0, false⟩, ⟨32061, 33085, 1024, 17, 5, 0, false⟩,
   ⟨33085, 34109, 1024, 16, 5, 0, false⟩, ⟨34109, 35133, 1024, 15, 4, 0, false⟩,
   ⟨35133, 36157, 1024, 14, 4, 0, false⟩, ⟨36157, 37181, 1024, 13, 4, 0, false⟩,
   ⟨37181, 38205, 1024, 12, 4, 0, false⟩, ⟨38205, 39229, 1024, 11, 4, 0, false⟩,
   ⟨39229, 41277, 1024, 10, 7, 1, false⟩, ⟨41277, 43325, 1024, 8, 6, 0, false⟩,
   ⟨43325, 45373, 1024, 6, 5, 0, false⟩, ⟨90746, 94525, 2048, 4, 3, 0, false⟩,
   ⟨94525, 98304, 2048, 2, 2, 0, false⟩]
def pcp048_od4_s1_boxes : List OddFastBox :=
  pcp048_od4_s1_boxes_c0 ++ pcp048_od4_s1_boxes_c1
private theorem pcp048_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 4 48 1 98304 2048
      12093 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 4 48 1 98304 2048
      6559 1024 (pcp048_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_59 <|
  hr
private theorem pcp048_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 4 48 1 98304 2048
      12093 1024 pcp048_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp048_od4_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp048_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp048_pPos pcp048_pNeg pcp048_pPosCol pcp048_pNegCol
      2585 2592 6650 6700 5000 4 48 1 98304 2048
      6559 1024 pcp048_od4_s1_boxes = true :=
  pcp048_od4_s1_ok_s0 <|
  pcp048_od4_s1_ok_last

theorem pcp048_od4_s1 :
    OnRect 2585 2592 6650 6700 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp048_alpha 48 1 4
        6559 1024 98304 2048) :=
  pcp048_oddSeg 4 6559 1024 (by decide) 98304 2048 (by decide)
    pcp048_od4_s1_boxes rfl pcp048_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
