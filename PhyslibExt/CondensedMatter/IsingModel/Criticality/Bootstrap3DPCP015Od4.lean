/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP015Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[693/500,347/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp015_od4_s0_0 :
    pcp015_odBoxOk 4
      ⟨160, 161, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_1 :
    pcp015_odBoxOk 4
      ⟨161, 163, 32, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_2 :
    pcp015_odBoxOk 4
      ⟨163, 165, 32, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_3 :
    pcp015_odBoxOk 4
      ⟨165, 169, 32, 43, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_4 :
    pcp015_odBoxOk 4
      ⟨169, 173, 32, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_5 :
    pcp015_odBoxOk 4
      ⟨173, 177, 32, 43, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_6 :
    pcp015_odBoxOk 4
      ⟨177, 179, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_7 :
    pcp015_odBoxOk 4
      ⟨179, 181, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_8 :
    pcp015_odBoxOk 4
      ⟨181, 183, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_9 :
    pcp015_odBoxOk 4
      ⟨183, 185, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_10 :
    pcp015_odBoxOk 4
      ⟨185, 187, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_11 :
    pcp015_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_12 :
    pcp015_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_13 :
    pcp015_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_14 :
    pcp015_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_15 :
    pcp015_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_16 :
    pcp015_odBoxOk 4
      ⟨192, 193, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_17 :
    pcp015_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_18 :
    pcp015_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_19 :
    pcp015_odBoxOk 4
      ⟨388, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_20 :
    pcp015_odBoxOk 4
      ⟨778, 779, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_21 :
    pcp015_odBoxOk 4
      ⟨1558, 1559, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_22 :
    pcp015_odBoxOk 4
      ⟨1559, 1560, 256, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s0_23 :
    pcp015_odBoxOk 4
      ⟨6240, 6241, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
def pcp015_od4_s0_boxes : List OddFastBox :=
  [⟨160, 161, 32, 43, 12, 1, true⟩, ⟨161, 163, 32, 43, 11, 1, true⟩,
   ⟨163, 165, 32, 43, 10, 1, true⟩, ⟨165, 169, 32, 43, 12, 4, true⟩,
   ⟨169, 173, 32, 43, 12, 1, true⟩, ⟨173, 177, 32, 43, 13, 4, true⟩,
   ⟨177, 179, 32, 43, 11, 1, false⟩, ⟨179, 181, 32, 43, 11, 1, false⟩,
   ⟨181, 183, 32, 43, 11, 1, false⟩, ⟨183, 185, 32, 43, 11, 1, false⟩,
   ⟨185, 187, 32, 43, 13, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨192, 193, 32, 42, 14, 1, false⟩, ⟨386, 387, 64, 42, 12, 1, false⟩,
   ⟨387, 388, 64, 42, 13, 1, false⟩, ⟨388, 389, 64, 42, 14, 1, false⟩,
   ⟨778, 779, 128, 42, 14, 1, false⟩, ⟨1558, 1559, 256, 48, 14, 1, false⟩,
   ⟨1559, 1560, 256, 48, 16, 1, false⟩, ⟨6240, 6241, 1024, 48, 17, 1, false⟩]
theorem pcp015_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 4 48 1 6241 1024 160 32 pcp015_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp015_od4_s0 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 4
        160 32 6241 1024) :=
  pcp015_oddSeg 4 160 32 (by decide) 6241 1024 (by decide)
    pcp015_od4_s0_boxes rfl pcp015_od4_s0_ok

theorem pcp015_od4_s1_0 :
    pcp015_odBoxOk 4
      ⟨6305, 6307, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_1 :
    pcp015_odBoxOk 4
      ⟨6307, 6311, 1024, 48, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_2 :
    pcp015_odBoxOk 4
      ⟨6311, 6319, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_3 :
    pcp015_odBoxOk 4
      ⟨6319, 6335, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_4 :
    pcp015_odBoxOk 4
      ⟨6335, 6351, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_5 :
    pcp015_odBoxOk 4
      ⟨6351, 6367, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_6 :
    pcp015_odBoxOk 4
      ⟨6367, 6399, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_7 :
    pcp015_odBoxOk 4
      ⟨6399, 6431, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_8 :
    pcp015_odBoxOk 4
      ⟨6431, 6463, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_9 :
    pcp015_odBoxOk 4
      ⟨6463, 6495, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_10 :
    pcp015_odBoxOk 4
      ⟨6495, 6527, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_11 :
    pcp015_odBoxOk 4
      ⟨6527, 6591, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_12 :
    pcp015_odBoxOk 4
      ⟨6591, 6655, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_13 :
    pcp015_odBoxOk 4
      ⟨6655, 6719, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_14 :
    pcp015_odBoxOk 4
      ⟨6719, 6783, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_15 :
    pcp015_odBoxOk 4
      ⟨6783, 6847, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_16 :
    pcp015_odBoxOk 4
      ⟨6847, 6911, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_17 :
    pcp015_odBoxOk 4
      ⟨6911, 6975, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_18 :
    pcp015_odBoxOk 4
      ⟨6975, 7039, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_19 :
    pcp015_odBoxOk 4
      ⟨7039, 7167, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_20 :
    pcp015_odBoxOk 4
      ⟨7167, 7295, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_21 :
    pcp015_odBoxOk 4
      ⟨7295, 7423, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_22 :
    pcp015_odBoxOk 4
      ⟨7423, 7551, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_23 :
    pcp015_odBoxOk 4
      ⟨7551, 7679, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_24 :
    pcp015_odBoxOk 4
      ⟨7679, 7807, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_25 :
    pcp015_odBoxOk 4
      ⟨7807, 7935, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_26 :
    pcp015_odBoxOk 4
      ⟨7935, 8063, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_27 :
    pcp015_odBoxOk 4
      ⟨8063, 8191, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_28 :
    pcp015_odBoxOk 4
      ⟨8191, 8319, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_29 :
    pcp015_odBoxOk 4
      ⟨8319, 8447, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_30 :
    pcp015_odBoxOk 4
      ⟨8447, 8575, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_31 :
    pcp015_odBoxOk 4
      ⟨8575, 8703, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_32 :
    pcp015_odBoxOk 4
      ⟨8703, 8831, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_33 :
    pcp015_odBoxOk 4
      ⟨8831, 8959, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_34 :
    pcp015_odBoxOk 4
      ⟨8959, 9087, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_35 :
    pcp015_odBoxOk 4
      ⟨9087, 9215, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_36 :
    pcp015_odBoxOk 4
      ⟨9215, 9343, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_37 :
    pcp015_odBoxOk 4
      ⟨9343, 9471, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_38 :
    pcp015_odBoxOk 4
      ⟨9471, 9599, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_39 :
    pcp015_odBoxOk 4
      ⟨9599, 9727, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_40 :
    pcp015_odBoxOk 4
      ⟨9727, 9855, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_41 :
    pcp015_odBoxOk 4
      ⟨9855, 9983, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_42 :
    pcp015_odBoxOk 4
      ⟨9983, 10111, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_43 :
    pcp015_odBoxOk 4
      ⟨10111, 10239, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_44 :
    pcp015_odBoxOk 4
      ⟨10239, 10367, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_45 :
    pcp015_odBoxOk 4
      ⟨10367, 10431, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_46 :
    pcp015_odBoxOk 4
      ⟨10431, 10495, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_47 :
    pcp015_odBoxOk 4
      ⟨10495, 10559, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_48 :
    pcp015_odBoxOk 4
      ⟨10559, 10623, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_49 :
    pcp015_odBoxOk 4
      ⟨10623, 10687, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_50 :
    pcp015_odBoxOk 4
      ⟨10687, 10751, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_51 :
    pcp015_odBoxOk 4
      ⟨10751, 10815, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_52 :
    pcp015_odBoxOk 4
      ⟨10815, 10879, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_53 :
    pcp015_odBoxOk 4
      ⟨10879, 10943, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_54 :
    pcp015_odBoxOk 4
      ⟨10943, 11007, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_55 :
    pcp015_odBoxOk 4
      ⟨11007, 11071, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_56 :
    pcp015_odBoxOk 4
      ⟨11071, 11135, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_57 :
    pcp015_odBoxOk 4
      ⟨11135, 11199, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_58 :
    pcp015_odBoxOk 4
      ⟨11199, 11263, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_59 :
    pcp015_odBoxOk 4
      ⟨11263, 11327, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_60 :
    pcp015_odBoxOk 4
      ⟨11327, 11391, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_61 :
    pcp015_odBoxOk 4
      ⟨11391, 11455, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_62 :
    pcp015_odBoxOk 4
      ⟨11455, 11519, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_63 :
    pcp015_odBoxOk 4
      ⟨11519, 11583, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_64 :
    pcp015_odBoxOk 4
      ⟨11583, 11647, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_65 :
    pcp015_odBoxOk 4
      ⟨11647, 11711, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_66 :
    pcp015_odBoxOk 4
      ⟨11711, 11775, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_67 :
    pcp015_odBoxOk 4
      ⟨11775, 11839, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_68 :
    pcp015_odBoxOk 4
      ⟨11839, 11967, 1024, 37, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_69 :
    pcp015_odBoxOk 4
      ⟨11967, 12095, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_70 :
    pcp015_odBoxOk 4
      ⟨12095, 12223, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_71 :
    pcp015_odBoxOk 4
      ⟨12223, 12351, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_72 :
    pcp015_odBoxOk 4
      ⟨12351, 12479, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_73 :
    pcp015_odBoxOk 4
      ⟨12479, 12607, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_74 :
    pcp015_odBoxOk 4
      ⟨12607, 12735, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_75 :
    pcp015_odBoxOk 4
      ⟨12735, 12863, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_76 :
    pcp015_odBoxOk 4
      ⟨12863, 12991, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_77 :
    pcp015_odBoxOk 4
      ⟨12991, 13119, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_78 :
    pcp015_odBoxOk 4
      ⟨13119, 13375, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_79 :
    pcp015_odBoxOk 4
      ⟨13375, 13631, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_80 :
    pcp015_odBoxOk 4
      ⟨13631, 13887, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_81 :
    pcp015_odBoxOk 4
      ⟨13887, 14143, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_82 :
    pcp015_odBoxOk 4
      ⟨14143, 14399, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_83 :
    pcp015_odBoxOk 4
      ⟨14399, 14655, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_84 :
    pcp015_odBoxOk 4
      ⟨14655, 14911, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_85 :
    pcp015_odBoxOk 4
      ⟨14911, 15167, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_86 :
    pcp015_odBoxOk 4
      ⟨15167, 15423, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_87 :
    pcp015_odBoxOk 4
      ⟨15423, 15679, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_88 :
    pcp015_odBoxOk 4
      ⟨15679, 15935, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_89 :
    pcp015_odBoxOk 4
      ⟨15935, 16191, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_90 :
    pcp015_odBoxOk 4
      ⟨16191, 16703, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_91 :
    pcp015_odBoxOk 4
      ⟨16703, 17215, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_92 :
    pcp015_odBoxOk 4
      ⟨17215, 17727, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_93 :
    pcp015_odBoxOk 4
      ⟨17727, 18239, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_94 :
    pcp015_odBoxOk 4
      ⟨18239, 18751, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_95 :
    pcp015_odBoxOk 4
      ⟨18751, 19263, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_96 :
    pcp015_odBoxOk 4
      ⟨19263, 19775, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_97 :
    pcp015_odBoxOk 4
      ⟨19775, 20287, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_98 :
    pcp015_odBoxOk 4
      ⟨20287, 20799, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_99 :
    pcp015_odBoxOk 4
      ⟨20799, 21311, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_100 :
    pcp015_odBoxOk 4
      ⟨21311, 21823, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_101 :
    pcp015_odBoxOk 4
      ⟨21823, 22335, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_102 :
    pcp015_odBoxOk 4
      ⟨22335, 22847, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_103 :
    pcp015_odBoxOk 4
      ⟨22847, 23871, 1024, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_104 :
    pcp015_odBoxOk 4
      ⟨23871, 24895, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_105 :
    pcp015_odBoxOk 4
      ⟨24895, 25919, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_106 :
    pcp015_odBoxOk 4
      ⟨25919, 26943, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_107 :
    pcp015_odBoxOk 4
      ⟨26943, 27967, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_108 :
    pcp015_odBoxOk 4
      ⟨27967, 28991, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_109 :
    pcp015_odBoxOk 4
      ⟨28991, 30015, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_110 :
    pcp015_odBoxOk 4
      ⟨30015, 31039, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_111 :
    pcp015_odBoxOk 4
      ⟨31039, 32063, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_112 :
    pcp015_odBoxOk 4
      ⟨32063, 33087, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_113 :
    pcp015_odBoxOk 4
      ⟨33087, 34111, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_114 :
    pcp015_odBoxOk 4
      ⟨34111, 35135, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_115 :
    pcp015_odBoxOk 4
      ⟨35135, 36159, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_116 :
    pcp015_odBoxOk 4
      ⟨36159, 37183, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_117 :
    pcp015_odBoxOk 4
      ⟨37183, 39231, 1024, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_118 :
    pcp015_odBoxOk 4
      ⟨39231, 41279, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_119 :
    pcp015_odBoxOk 4
      ⟨41279, 43327, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_120 :
    pcp015_odBoxOk 4
      ⟨43327, 45375, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_121 :
    pcp015_odBoxOk 4
      ⟨90750, 94527, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp015_od4_s1_122 :
    pcp015_odBoxOk 4
      ⟨94527, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp015_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6305, 6307, 1024, 48, 13, 1, false⟩, ⟨6307, 6311, 1024, 48, 13, 1, false⟩,
   ⟨6311, 6319, 1024, 42, 13, 1, false⟩, ⟨6319, 6335, 1024, 42, 13, 1, false⟩,
   ⟨6335, 6351, 1024, 42, 12, 1, false⟩, ⟨6351, 6367, 1024, 42, 12, 1, false⟩,
   ⟨6367, 6399, 1024, 42, 13, 1, false⟩, ⟨6399, 6431, 1024, 42, 11, 1, false⟩,
   ⟨6431, 6463, 1024, 42, 11, 1, false⟩, ⟨6463, 6495, 1024, 42, 11, 1, false⟩,
   ⟨6495, 6527, 1024, 42, 10, 1, false⟩, ⟨6527, 6591, 1024, 42, 12, 1, false⟩,
   ⟨6591, 6655, 1024, 42, 11, 1, false⟩, ⟨6655, 6719, 1024, 42, 10, 1, false⟩,
   ⟨6719, 6783, 1024, 42, 9, 1, false⟩, ⟨6783, 6847, 1024, 42, 9, 1, false⟩,
   ⟨6847, 6911, 1024, 42, 9, 1, false⟩, ⟨6911, 6975, 1024, 42, 9, 1, false⟩,
   ⟨6975, 7039, 1024, 42, 8, 1, false⟩, ⟨7039, 7167, 1024, 42, 11, 1, false⟩,
   ⟨7167, 7295, 1024, 42, 9, 1, false⟩, ⟨7295, 7423, 1024, 41, 9, 1, false⟩,
   ⟨7423, 7551, 1024, 41, 9, 1, false⟩, ⟨7551, 7679, 1024, 41, 8, 1, false⟩,
   ⟨7679, 7807, 1024, 41, 8, 1, false⟩, ⟨7807, 7935, 1024, 41, 8, 1, false⟩,
   ⟨7935, 8063, 1024, 41, 8, 1, false⟩, ⟨8063, 8191, 1024, 41, 8, 1, false⟩,
   ⟨8191, 8319, 1024, 41, 8, 1, false⟩, ⟨8319, 8447, 1024, 40, 8, 1, false⟩,
   ⟨8447, 8575, 1024, 40, 8, 1, false⟩, ⟨8575, 8703, 1024, 40, 7, 1, false⟩,
   ⟨8703, 8831, 1024, 40, 7, 1, false⟩, ⟨8831, 8959, 1024, 40, 7, 1, false⟩,
   ⟨8959, 9087, 1024, 40, 7, 1, false⟩, ⟨9087, 9215, 1024, 40, 7, 1, false⟩,
   ⟨9215, 9343, 1024, 40, 8, 1, false⟩, ⟨9343, 9471, 1024, 39, 8, 1, false⟩,
   ⟨9471, 9599, 1024, 39, 8, 1, false⟩, ⟨9599, 9727, 1024, 39, 8, 1, false⟩,
   ⟨9727, 9855, 1024, 39, 8, 1, false⟩, ⟨9855, 9983, 1024, 39, 8, 1, false⟩,
   ⟨9983, 10111, 1024, 39, 9, 1, false⟩, ⟨10111, 10239, 1024, 39, 9, 1, false⟩,
   ⟨10239, 10367, 1024, 39, 10, 1, false⟩, ⟨10367, 10431, 1024, 38, 8, 1, false⟩,
   ⟨10431, 10495, 1024, 38, 8, 1, false⟩, ⟨10495, 10559, 1024, 38, 8, 1, false⟩,
   ⟨10559, 10623, 1024, 38, 8, 1, false⟩, ⟨10623, 10687, 1024, 38, 8, 1, false⟩,
   ⟨10687, 10751, 1024, 38, 9, 1, false⟩, ⟨10751, 10815, 1024, 38, 9, 1, false⟩,
   ⟨10815, 10879, 1024, 38, 9, 1, false⟩, ⟨10879, 10943, 1024, 38, 9, 1, false⟩,
   ⟨10943, 11007, 1024, 38, 9, 1, false⟩, ⟨11007, 11071, 1024, 38, 9, 1, false⟩,
   ⟨11071, 11135, 1024, 38, 9, 1, false⟩, ⟨11135, 11199, 1024, 38, 9, 1, false⟩,
   ⟨11199, 11263, 1024, 38, 9, 1, false⟩, ⟨11263, 11327, 1024, 38, 9, 1, false⟩]
def pcp015_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11327, 11391, 1024, 37, 9, 1, false⟩, ⟨11391, 11455, 1024, 37, 9, 1, false⟩,
   ⟨11455, 11519, 1024, 37, 9, 1, false⟩, ⟨11519, 11583, 1024, 37, 9, 1, false⟩,
   ⟨11583, 11647, 1024, 37, 8, 1, false⟩, ⟨11647, 11711, 1024, 37, 8, 1, false⟩,
   ⟨11711, 11775, 1024, 37, 8, 1, false⟩, ⟨11775, 11839, 1024, 37, 7, 1, false⟩,
   ⟨11839, 11967, 1024, 37, 11, 1, false⟩, ⟨11967, 12095, 1024, 37, 9, 1, false⟩,
   ⟨12095, 12223, 1024, 37, 8, 1, false⟩, ⟨12223, 12351, 1024, 37, 7, 1, false⟩,
   ⟨12351, 12479, 1024, 36, 7, 1, false⟩, ⟨12479, 12607, 1024, 36, 7, 1, false⟩,
   ⟨12607, 12735, 1024, 36, 7, 1, false⟩, ⟨12735, 12863, 1024, 36, 7, 1, false⟩,
   ⟨12863, 12991, 1024, 36, 6, 1, false⟩, ⟨12991, 13119, 1024, 36, 6, 1, false⟩,
   ⟨13119, 13375, 1024, 36, 9, 1, false⟩, ⟨13375, 13631, 1024, 35, 7, 1, false⟩,
   ⟨13631, 13887, 1024, 35, 7, 1, false⟩, ⟨13887, 14143, 1024, 35, 6, 1, false⟩,
   ⟨14143, 14399, 1024, 35, 6, 1, false⟩, ⟨14399, 14655, 1024, 34, 6, 1, false⟩,
   ⟨14655, 14911, 1024, 34, 6, 1, false⟩, ⟨14911, 15167, 1024, 34, 5, 1, false⟩,
   ⟨15167, 15423, 1024, 34, 5, 1, false⟩, ⟨15423, 15679, 1024, 33, 5, 1, false⟩,
   ⟨15679, 15935, 1024, 33, 5, 1, false⟩, ⟨15935, 16191, 1024, 33, 5, 1, false⟩,
   ⟨16191, 16703, 1024, 33, 7, 1, false⟩, ⟨16703, 17215, 1024, 32, 6, 1, false⟩,
   ⟨17215, 17727, 1024, 32, 6, 1, false⟩, ⟨17727, 18239, 1024, 31, 6, 1, false⟩,
   ⟨18239, 18751, 1024, 31, 5, 1, false⟩, ⟨18751, 19263, 1024, 30, 5, 1, false⟩,
   ⟨19263, 19775, 1024, 30, 5, 1, false⟩, ⟨19775, 20287, 1024, 29, 6, 0, false⟩,
   ⟨20287, 20799, 1024, 29, 5, 0, false⟩, ⟨20799, 21311, 1024, 28, 5, 0, false⟩,
   ⟨21311, 21823, 1024, 28, 5, 0, false⟩, ⟨21823, 22335, 1024, 27, 5, 0, false⟩,
   ⟨22335, 22847, 1024, 27, 5, 0, false⟩, ⟨22847, 23871, 1024, 26, 7, 1, false⟩,
   ⟨23871, 24895, 1024, 25, 6, 1, false⟩, ⟨24895, 25919, 1024, 24, 6, 0, false⟩,
   ⟨25919, 26943, 1024, 23, 5, 0, false⟩, ⟨26943, 27967, 1024, 22, 5, 0, false⟩,
   ⟨27967, 28991, 1024, 21, 5, 0, false⟩, ⟨28991, 30015, 1024, 20, 5, 0, false⟩,
   ⟨30015, 31039, 1024, 19, 5, 0, false⟩, ⟨31039, 32063, 1024, 18, 5, 0, false⟩,
   ⟨32063, 33087, 1024, 17, 5, 0, false⟩, ⟨33087, 34111, 1024, 16, 5, 0, false⟩,
   ⟨34111, 35135, 1024, 15, 4, 0, false⟩, ⟨35135, 36159, 1024, 14, 4, 0, false⟩,
   ⟨36159, 37183, 1024, 13, 4, 0, false⟩, ⟨37183, 39231, 1024, 12, 8, 1, false⟩,
   ⟨39231, 41279, 1024, 10, 6, 0, false⟩, ⟨41279, 43327, 1024, 8, 5, 0, false⟩]
def pcp015_od4_s1_boxes_c2 : List OddFastBox :=
  [⟨43327, 45375, 1024, 6, 5, 0, false⟩, ⟨90750, 94527, 2048, 4, 4, 0, false⟩,
   ⟨94527, 98304, 2048, 2, 2, 0, false⟩]
def pcp015_od4_s1_boxes : List OddFastBox :=
  pcp015_od4_s1_boxes_c0 ++ pcp015_od4_s1_boxes_c1 ++ pcp015_od4_s1_boxes_c2
private theorem pcp015_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 4 48 1 98304 2048
      11327 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 4 48 1 98304 2048
      6305 1024 (pcp015_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_59 <|
  hr
private theorem pcp015_od4_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 4 48 1 98304 2048
      43327 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 4 48 1 98304 2048
      11327 1024 (pcp015_od4_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_119 <|
  hr
private theorem pcp015_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 4 48 1 98304 2048
      43327 1024 pcp015_od4_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp015_od4_s1_122 <|
  checkOddSegFast_nil (by decide)
theorem pcp015_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp015_pPos pcp015_pNeg pcp015_pPosCol pcp015_pNegCol
      515 517 1386 1388 1000 4 48 1 98304 2048
      6305 1024 pcp015_od4_s1_boxes = true :=
  pcp015_od4_s1_ok_s0 <|
  pcp015_od4_s1_ok_s1 <|
  pcp015_od4_s1_ok_last

theorem pcp015_od4_s1 :
    OnRect 515 517 1386 1388 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp015_alpha 48 1 4
        6305 1024 98304 2048) :=
  pcp015_oddSeg 4 6305 1024 (by decide) 98304 2048 (by decide)
    pcp015_od4_s1_boxes rfl pcp015_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
