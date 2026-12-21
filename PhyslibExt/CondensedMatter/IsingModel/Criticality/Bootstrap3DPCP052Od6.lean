/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP052Core

/-!
# Parent Odd Continuum Chunk 6 for `[1027/2000,103/200]x[257/200,129/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp052_od6_s0_0 :
    pcp052_odBoxOk 6
      ⟨112, 113, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_1 :
    pcp052_odBoxOk 6
      ⟨113, 114, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_2 :
    pcp052_odBoxOk 6
      ⟨114, 115, 16, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_3 :
    pcp052_odBoxOk 6
      ⟨230, 231, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_4 :
    pcp052_odBoxOk 6
      ⟨231, 232, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_5 :
    pcp052_odBoxOk 6
      ⟨232, 233, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_6 :
    pcp052_odBoxOk 6
      ⟨233, 234, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_7 :
    pcp052_odBoxOk 6
      ⟨234, 235, 32, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_8 :
    pcp052_odBoxOk 6
      ⟨235, 236, 32, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_9 :
    pcp052_odBoxOk 6
      ⟨472, 473, 64, 41, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_10 :
    pcp052_odBoxOk 6
      ⟨473, 474, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_11 :
    pcp052_odBoxOk 6
      ⟨474, 475, 64, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_12 :
    pcp052_odBoxOk 6
      ⟨475, 476, 64, 41, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_13 :
    pcp052_odBoxOk 6
      ⟨952, 953, 128, 41, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_14 :
    pcp052_odBoxOk 6
      ⟨953, 954, 128, 41, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_15 :
    pcp052_odBoxOk 6
      ⟨1908, 1909, 256, 47, 17, 4, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_16 :
    pcp052_odBoxOk 6
      ⟨3818, 3819, 512, 47, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp052_od6_s0_17 :
    pcp052_odBoxOk 6
      ⟨7638, 7639, 1024, 47, 19, 5, true⟩ = true := by
  decide +kernel
def pcp052_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 11, 1, true⟩, ⟨113, 114, 16, 41, 11, 1, true⟩,
   ⟨114, 115, 16, 41, 12, 1, true⟩, ⟨230, 231, 32, 41, 10, 1, true⟩,
   ⟨231, 232, 32, 41, 11, 1, true⟩, ⟨232, 233, 32, 41, 11, 1, true⟩,
   ⟨233, 234, 32, 41, 11, 1, true⟩, ⟨234, 235, 32, 41, 12, 1, true⟩,
   ⟨235, 236, 32, 41, 13, 1, true⟩, ⟨472, 473, 64, 41, 12, 1, true⟩,
   ⟨473, 474, 64, 41, 13, 1, true⟩, ⟨474, 475, 64, 41, 13, 1, true⟩,
   ⟨475, 476, 64, 41, 14, 4, true⟩, ⟨952, 953, 128, 41, 15, 1, true⟩,
   ⟨953, 954, 128, 41, 15, 4, true⟩, ⟨1908, 1909, 256, 47, 17, 4, true⟩,
   ⟨3818, 3819, 512, 47, 15, 5, true⟩, ⟨7638, 7639, 1024, 47, 19, 5, true⟩]
theorem pcp052_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 6 48 1 7639 1024 112 16 pcp052_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od6_s0 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 6
        112 16 7639 1024) :=
  pcp052_oddSeg 6 112 16 (by decide) 7639 1024 (by decide)
    pcp052_od6_s0_boxes rfl pcp052_od6_s0_ok

theorem pcp052_od6_s1_0 :
    pcp052_odBoxOk 6
      ⟨7687, 7689, 1024, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_1 :
    pcp052_odBoxOk 6
      ⟨7689, 7693, 1024, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_2 :
    pcp052_odBoxOk 6
      ⟨7693, 7701, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_3 :
    pcp052_odBoxOk 6
      ⟨7701, 7709, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_4 :
    pcp052_odBoxOk 6
      ⟨7709, 7725, 1024, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_5 :
    pcp052_odBoxOk 6
      ⟨7725, 7741, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_6 :
    pcp052_odBoxOk 6
      ⟨7741, 7757, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_7 :
    pcp052_odBoxOk 6
      ⟨7757, 7773, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_8 :
    pcp052_odBoxOk 6
      ⟨7773, 7805, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_9 :
    pcp052_odBoxOk 6
      ⟨7805, 7837, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_10 :
    pcp052_odBoxOk 6
      ⟨7837, 7869, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_11 :
    pcp052_odBoxOk 6
      ⟨7869, 7901, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_12 :
    pcp052_odBoxOk 6
      ⟨7901, 7933, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_13 :
    pcp052_odBoxOk 6
      ⟨7933, 7965, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_14 :
    pcp052_odBoxOk 6
      ⟨7965, 8029, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_15 :
    pcp052_odBoxOk 6
      ⟨8029, 8093, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_16 :
    pcp052_odBoxOk 6
      ⟨8093, 8157, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_17 :
    pcp052_odBoxOk 6
      ⟨8157, 8221, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_18 :
    pcp052_odBoxOk 6
      ⟨8221, 8285, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_19 :
    pcp052_odBoxOk 6
      ⟨8285, 8349, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_20 :
    pcp052_odBoxOk 6
      ⟨8349, 8413, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_21 :
    pcp052_odBoxOk 6
      ⟨8413, 8477, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_22 :
    pcp052_odBoxOk 6
      ⟨8477, 8605, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_23 :
    pcp052_odBoxOk 6
      ⟨8605, 8733, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_24 :
    pcp052_odBoxOk 6
      ⟨8733, 8861, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_25 :
    pcp052_odBoxOk 6
      ⟨8861, 8989, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_26 :
    pcp052_odBoxOk 6
      ⟨8989, 9117, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_27 :
    pcp052_odBoxOk 6
      ⟨9117, 9245, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_28 :
    pcp052_odBoxOk 6
      ⟨9245, 9373, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_29 :
    pcp052_odBoxOk 6
      ⟨9373, 9501, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_30 :
    pcp052_odBoxOk 6
      ⟨9501, 9629, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_31 :
    pcp052_odBoxOk 6
      ⟨9629, 9757, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_32 :
    pcp052_odBoxOk 6
      ⟨9757, 9885, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_33 :
    pcp052_odBoxOk 6
      ⟨9885, 10141, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_34 :
    pcp052_odBoxOk 6
      ⟨10141, 10397, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_35 :
    pcp052_odBoxOk 6
      ⟨10397, 10653, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_36 :
    pcp052_odBoxOk 6
      ⟨10653, 10909, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_37 :
    pcp052_odBoxOk 6
      ⟨10909, 11165, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_38 :
    pcp052_odBoxOk 6
      ⟨11165, 11421, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_39 :
    pcp052_odBoxOk 6
      ⟨11421, 11677, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_40 :
    pcp052_odBoxOk 6
      ⟨11677, 11933, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_41 :
    pcp052_odBoxOk 6
      ⟨11933, 12189, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_42 :
    pcp052_odBoxOk 6
      ⟨12189, 12445, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_43 :
    pcp052_odBoxOk 6
      ⟨12445, 12701, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_44 :
    pcp052_odBoxOk 6
      ⟨12701, 12957, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_45 :
    pcp052_odBoxOk 6
      ⟨12957, 13213, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_46 :
    pcp052_odBoxOk 6
      ⟨13213, 13725, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_47 :
    pcp052_odBoxOk 6
      ⟨13725, 14237, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_48 :
    pcp052_odBoxOk 6
      ⟨14237, 14749, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_49 :
    pcp052_odBoxOk 6
      ⟨14749, 15261, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_50 :
    pcp052_odBoxOk 6
      ⟨15261, 15773, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_51 :
    pcp052_odBoxOk 6
      ⟨15773, 16285, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_52 :
    pcp052_odBoxOk 6
      ⟨16285, 16797, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_53 :
    pcp052_odBoxOk 6
      ⟨16797, 17309, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_54 :
    pcp052_odBoxOk 6
      ⟨17309, 17821, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_55 :
    pcp052_odBoxOk 6
      ⟨17821, 18333, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_56 :
    pcp052_odBoxOk 6
      ⟨18333, 18845, 1024, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_57 :
    pcp052_odBoxOk 6
      ⟨18845, 19869, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_58 :
    pcp052_odBoxOk 6
      ⟨19869, 20893, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_59 :
    pcp052_odBoxOk 6
      ⟨20893, 21917, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_60 :
    pcp052_odBoxOk 6
      ⟨21917, 22941, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_61 :
    pcp052_odBoxOk 6
      ⟨22941, 23965, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_62 :
    pcp052_odBoxOk 6
      ⟨23965, 24989, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_63 :
    pcp052_odBoxOk 6
      ⟨24989, 26013, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_64 :
    pcp052_odBoxOk 6
      ⟨26013, 27037, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_65 :
    pcp052_odBoxOk 6
      ⟨27037, 28061, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_66 :
    pcp052_odBoxOk 6
      ⟨28061, 29085, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_67 :
    pcp052_odBoxOk 6
      ⟨29085, 31133, 1024, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_68 :
    pcp052_odBoxOk 6
      ⟨31133, 33181, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_69 :
    pcp052_odBoxOk 6
      ⟨33181, 35229, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_70 :
    pcp052_odBoxOk 6
      ⟨35229, 37277, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_71 :
    pcp052_odBoxOk 6
      ⟨37277, 39325, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_72 :
    pcp052_odBoxOk 6
      ⟨39325, 41373, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_73 :
    pcp052_odBoxOk 6
      ⟨41373, 43421, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_74 :
    pcp052_odBoxOk 6
      ⟨43421, 45469, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp052_od6_s1_75 :
    pcp052_odBoxOk 6
      ⟨45469, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp052_od6_s1_boxes : List OddFastBox :=
  [⟨7687, 7689, 1024, 47, 15, 1, false⟩, ⟨7689, 7693, 1024, 47, 14, 1, false⟩,
   ⟨7693, 7701, 1024, 41, 14, 1, false⟩, ⟨7701, 7709, 1024, 41, 13, 1, false⟩,
   ⟨7709, 7725, 1024, 41, 15, 1, false⟩, ⟨7725, 7741, 1024, 41, 13, 1, false⟩,
   ⟨7741, 7757, 1024, 41, 12, 1, false⟩, ⟨7757, 7773, 1024, 41, 11, 1, false⟩,
   ⟨7773, 7805, 1024, 41, 13, 1, false⟩, ⟨7805, 7837, 1024, 41, 11, 1, false⟩,
   ⟨7837, 7869, 1024, 41, 11, 1, false⟩, ⟨7869, 7901, 1024, 41, 10, 1, false⟩,
   ⟨7901, 7933, 1024, 41, 10, 1, false⟩, ⟨7933, 7965, 1024, 41, 9, 1, false⟩,
   ⟨7965, 8029, 1024, 41, 11, 1, false⟩, ⟨8029, 8093, 1024, 41, 10, 1, false⟩,
   ⟨8093, 8157, 1024, 41, 9, 1, false⟩, ⟨8157, 8221, 1024, 41, 9, 1, false⟩,
   ⟨8221, 8285, 1024, 40, 9, 1, false⟩, ⟨8285, 8349, 1024, 40, 8, 1, false⟩,
   ⟨8349, 8413, 1024, 40, 8, 1, false⟩, ⟨8413, 8477, 1024, 40, 8, 1, false⟩,
   ⟨8477, 8605, 1024, 40, 10, 1, false⟩, ⟨8605, 8733, 1024, 40, 9, 1, false⟩,
   ⟨8733, 8861, 1024, 40, 8, 1, false⟩, ⟨8861, 8989, 1024, 40, 8, 1, false⟩,
   ⟨8989, 9117, 1024, 40, 7, 1, false⟩, ⟨9117, 9245, 1024, 40, 7, 1, false⟩,
   ⟨9245, 9373, 1024, 39, 7, 1, false⟩, ⟨9373, 9501, 1024, 39, 7, 1, false⟩,
   ⟨9501, 9629, 1024, 39, 7, 1, false⟩, ⟨9629, 9757, 1024, 39, 7, 1, false⟩,
   ⟨9757, 9885, 1024, 39, 7, 1, false⟩, ⟨9885, 10141, 1024, 39, 9, 1, false⟩,
   ⟨10141, 10397, 1024, 39, 8, 1, false⟩, ⟨10397, 10653, 1024, 38, 7, 1, false⟩,
   ⟨10653, 10909, 1024, 38, 7, 1, false⟩, ⟨10909, 11165, 1024, 38, 7, 1, false⟩,
   ⟨11165, 11421, 1024, 38, 6, 1, false⟩, ⟨11421, 11677, 1024, 37, 6, 1, false⟩,
   ⟨11677, 11933, 1024, 37, 6, 1, false⟩, ⟨11933, 12189, 1024, 37, 6, 1, false⟩,
   ⟨12189, 12445, 1024, 37, 5, 1, false⟩, ⟨12445, 12701, 1024, 36, 5, 1, false⟩,
   ⟨12701, 12957, 1024, 36, 5, 1, false⟩, ⟨12957, 13213, 1024, 36, 5, 1, false⟩,
   ⟨13213, 13725, 1024, 36, 7, 1, false⟩, ⟨13725, 14237, 1024, 35, 7, 1, false⟩,
   ⟨14237, 14749, 1024, 35, 6, 1, false⟩, ⟨14749, 15261, 1024, 34, 6, 1, false⟩,
   ⟨15261, 15773, 1024, 34, 5, 1, false⟩, ⟨15773, 16285, 1024, 33, 5, 1, false⟩,
   ⟨16285, 16797, 1024, 33, 5, 1, false⟩, ⟨16797, 17309, 1024, 32, 5, 1, false⟩,
   ⟨17309, 17821, 1024, 32, 5, 1, false⟩, ⟨17821, 18333, 1024, 31, 6, 0, false⟩,
   ⟨18333, 18845, 1024, 31, 5, 0, false⟩, ⟨18845, 19869, 1024, 30, 7, 1, false⟩,
   ⟨19869, 20893, 1024, 29, 6, 1, false⟩, ⟨20893, 21917, 1024, 28, 6, 0, false⟩,
   ⟨21917, 22941, 1024, 27, 5, 0, false⟩, ⟨22941, 23965, 1024, 26, 5, 0, false⟩,
   ⟨23965, 24989, 1024, 25, 5, 0, false⟩, ⟨24989, 26013, 1024, 24, 5, 0, false⟩,
   ⟨26013, 27037, 1024, 23, 4, 0, false⟩, ⟨27037, 28061, 1024, 22, 4, 0, false⟩,
   ⟨28061, 29085, 1024, 21, 4, 0, false⟩, ⟨29085, 31133, 1024, 20, 7, 1, false⟩,
   ⟨31133, 33181, 1024, 18, 6, 0, false⟩, ⟨33181, 35229, 1024, 16, 5, 0, false⟩,
   ⟨35229, 37277, 1024, 14, 5, 0, false⟩, ⟨37277, 39325, 1024, 12, 5, 0, false⟩,
   ⟨39325, 41373, 1024, 10, 5, 0, false⟩, ⟨41373, 43421, 1024, 8, 4, 0, false⟩,
   ⟨43421, 45469, 1024, 6, 4, 0, false⟩, ⟨45469, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp052_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp052_pPos pcp052_pNeg pcp052_pPosCol pcp052_pNegCol
      1027 1030 2570 2580 2000 6 48 1 49152 1024 7687 1024 pcp052_od6_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp052_od6_s1_75 <|
  checkOddSegFast_nil (by decide)

theorem pcp052_od6_s1 :
    OnRect 1027 1030 2570 2580 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp052_alpha 48 1 6
        7687 1024 49152 1024) :=
  pcp052_oddSeg 6 7687 1024 (by decide) 49152 1024 (by decide)
    pcp052_od6_s1_boxes rfl pcp052_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
