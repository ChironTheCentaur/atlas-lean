/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP079Core

/-!
# Parent Odd Continuum Chunk 5 for `[1021/2000,64/125]x[523/400,527/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp079_od5_s0_0 :
    pcp079_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_1 :
    pcp079_odBoxOk 5
      ⟨98, 99, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_2 :
    pcp079_odBoxOk 5
      ⟨99, 100, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_3 :
    pcp079_odBoxOk 5
      ⟨100, 101, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_4 :
    pcp079_odBoxOk 5
      ⟨101, 102, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_5 :
    pcp079_odBoxOk 5
      ⟨102, 103, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_6 :
    pcp079_odBoxOk 5
      ⟨103, 104, 16, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_7 :
    pcp079_odBoxOk 5
      ⟨208, 209, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_8 :
    pcp079_odBoxOk 5
      ⟨209, 210, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_9 :
    pcp079_odBoxOk 5
      ⟨210, 211, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_10 :
    pcp079_odBoxOk 5
      ⟨211, 212, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_11 :
    pcp079_odBoxOk 5
      ⟨212, 213, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_12 :
    pcp079_odBoxOk 5
      ⟨213, 214, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_13 :
    pcp079_odBoxOk 5
      ⟨214, 215, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_14 :
    pcp079_odBoxOk 5
      ⟨215, 216, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_15 :
    pcp079_odBoxOk 5
      ⟨432, 433, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_16 :
    pcp079_odBoxOk 5
      ⟨433, 434, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_17 :
    pcp079_odBoxOk 5
      ⟨434, 435, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_18 :
    pcp079_odBoxOk 5
      ⟨435, 436, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_19 :
    pcp079_odBoxOk 5
      ⟨436, 437, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_20 :
    pcp079_odBoxOk 5
      ⟨874, 875, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_21 :
    pcp079_odBoxOk 5
      ⟨875, 876, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_22 :
    pcp079_odBoxOk 5
      ⟨1752, 1753, 256, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_23 :
    pcp079_odBoxOk 5
      ⟨3506, 3507, 512, 48, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s0_24 :
    pcp079_odBoxOk 5
      ⟨7014, 7015, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
def pcp079_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 12, 4, true⟩, ⟨98, 99, 16, 42, 9, 1, true⟩, ⟨99, 100, 16, 42, 10, 1, true⟩,
   ⟨100, 101, 16, 42, 10, 1, true⟩, ⟨101, 102, 16, 42, 11, 1, true⟩,
   ⟨102, 103, 16, 42, 11, 1, true⟩, ⟨103, 104, 16, 42, 13, 4, true⟩,
   ⟨208, 209, 32, 42, 11, 1, false⟩, ⟨209, 210, 32, 42, 11, 1, false⟩,
   ⟨210, 211, 32, 42, 11, 1, false⟩, ⟨211, 212, 32, 42, 11, 1, false⟩,
   ⟨212, 213, 32, 42, 11, 1, false⟩, ⟨213, 214, 32, 42, 12, 1, false⟩,
   ⟨214, 215, 32, 42, 12, 1, false⟩, ⟨215, 216, 32, 42, 14, 1, false⟩,
   ⟨432, 433, 64, 42, 11, 1, false⟩, ⟨433, 434, 64, 42, 12, 1, false⟩,
   ⟨434, 435, 64, 42, 12, 1, false⟩, ⟨435, 436, 64, 42, 13, 1, false⟩,
   ⟨436, 437, 64, 42, 14, 1, false⟩, ⟨874, 875, 128, 42, 13, 1, false⟩,
   ⟨875, 876, 128, 42, 14, 1, false⟩, ⟨1752, 1753, 256, 48, 15, 1, false⟩,
   ⟨3506, 3507, 512, 48, 15, 2, false⟩, ⟨7014, 7015, 1024, 48, 16, 2, false⟩]
theorem pcp079_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp079_pPos pcp079_pNeg pcp079_pPosCol pcp079_pNegCol
      1021 1024 2615 2635 2000 5 48 1 7015 1024 48 8 pcp079_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s0_24 <|
  checkOddSegFast_nil (by decide)

theorem pcp079_od5_s0 :
    OnRect 1021 1024 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp079_alpha 48 1 5
        48 8 7015 1024) :=
  pcp079_oddSeg 5 48 8 (by decide) 7015 1024 (by decide)
    pcp079_od5_s0_boxes rfl pcp079_od5_s0_ok

theorem pcp079_od5_s1_0 :
    pcp079_odBoxOk 5
      ⟨7399, 7401, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_1 :
    pcp079_odBoxOk 5
      ⟨7401, 7405, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_2 :
    pcp079_odBoxOk 5
      ⟨7405, 7413, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_3 :
    pcp079_odBoxOk 5
      ⟨7413, 7429, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_4 :
    pcp079_odBoxOk 5
      ⟨7429, 7445, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_5 :
    pcp079_odBoxOk 5
      ⟨7445, 7477, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_6 :
    pcp079_odBoxOk 5
      ⟨7477, 7509, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_7 :
    pcp079_odBoxOk 5
      ⟨7509, 7541, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_8 :
    pcp079_odBoxOk 5
      ⟨7541, 7573, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_9 :
    pcp079_odBoxOk 5
      ⟨7573, 7605, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_10 :
    pcp079_odBoxOk 5
      ⟨7605, 7637, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_11 :
    pcp079_odBoxOk 5
      ⟨7637, 7701, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_12 :
    pcp079_odBoxOk 5
      ⟨7701, 7765, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_13 :
    pcp079_odBoxOk 5
      ⟨7765, 7829, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_14 :
    pcp079_odBoxOk 5
      ⟨7829, 7893, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_15 :
    pcp079_odBoxOk 5
      ⟨7893, 7957, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_16 :
    pcp079_odBoxOk 5
      ⟨7957, 8021, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_17 :
    pcp079_odBoxOk 5
      ⟨8021, 8085, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_18 :
    pcp079_odBoxOk 5
      ⟨8085, 8149, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_19 :
    pcp079_odBoxOk 5
      ⟨8149, 8277, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_20 :
    pcp079_odBoxOk 5
      ⟨8277, 8405, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_21 :
    pcp079_odBoxOk 5
      ⟨8405, 8533, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_22 :
    pcp079_odBoxOk 5
      ⟨8533, 8661, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_23 :
    pcp079_odBoxOk 5
      ⟨8661, 8789, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_24 :
    pcp079_odBoxOk 5
      ⟨8789, 8917, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_25 :
    pcp079_odBoxOk 5
      ⟨8917, 9045, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_26 :
    pcp079_odBoxOk 5
      ⟨9045, 9173, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_27 :
    pcp079_odBoxOk 5
      ⟨9173, 9301, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_28 :
    pcp079_odBoxOk 5
      ⟨9301, 9429, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_29 :
    pcp079_odBoxOk 5
      ⟨9429, 9685, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_30 :
    pcp079_odBoxOk 5
      ⟨9685, 9941, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_31 :
    pcp079_odBoxOk 5
      ⟨9941, 10197, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_32 :
    pcp079_odBoxOk 5
      ⟨10197, 10453, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_33 :
    pcp079_odBoxOk 5
      ⟨10453, 10709, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_34 :
    pcp079_odBoxOk 5
      ⟨10709, 10965, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_35 :
    pcp079_odBoxOk 5
      ⟨10965, 11221, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_36 :
    pcp079_odBoxOk 5
      ⟨11221, 11477, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_37 :
    pcp079_odBoxOk 5
      ⟨11477, 11733, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_38 :
    pcp079_odBoxOk 5
      ⟨11733, 11989, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_39 :
    pcp079_odBoxOk 5
      ⟨11989, 12501, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_40 :
    pcp079_odBoxOk 5
      ⟨12501, 13013, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_41 :
    pcp079_odBoxOk 5
      ⟨13013, 13525, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_42 :
    pcp079_odBoxOk 5
      ⟨13525, 14037, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_43 :
    pcp079_odBoxOk 5
      ⟨14037, 14549, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_44 :
    pcp079_odBoxOk 5
      ⟨14549, 15061, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_45 :
    pcp079_odBoxOk 5
      ⟨15061, 15573, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_46 :
    pcp079_odBoxOk 5
      ⟨15573, 16085, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_47 :
    pcp079_odBoxOk 5
      ⟨16085, 16597, 1024, 33, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_48 :
    pcp079_odBoxOk 5
      ⟨16597, 17109, 1024, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_49 :
    pcp079_odBoxOk 5
      ⟨17109, 17621, 1024, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_50 :
    pcp079_odBoxOk 5
      ⟨17621, 18645, 1024, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_51 :
    pcp079_odBoxOk 5
      ⟨18645, 19669, 1024, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_52 :
    pcp079_odBoxOk 5
      ⟨19669, 20693, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_53 :
    pcp079_odBoxOk 5
      ⟨20693, 21717, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_54 :
    pcp079_odBoxOk 5
      ⟨21717, 22741, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_55 :
    pcp079_odBoxOk 5
      ⟨22741, 23765, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_56 :
    pcp079_odBoxOk 5
      ⟨23765, 24789, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_57 :
    pcp079_odBoxOk 5
      ⟨24789, 25813, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_58 :
    pcp079_odBoxOk 5
      ⟨25813, 26837, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_59 :
    pcp079_odBoxOk 5
      ⟨26837, 27861, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_60 :
    pcp079_odBoxOk 5
      ⟨27861, 28885, 1024, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_61 :
    pcp079_odBoxOk 5
      ⟨28885, 30933, 1024, 20, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_62 :
    pcp079_odBoxOk 5
      ⟨30933, 32981, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_63 :
    pcp079_odBoxOk 5
      ⟨32981, 35029, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_64 :
    pcp079_odBoxOk 5
      ⟨35029, 37077, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_65 :
    pcp079_odBoxOk 5
      ⟨37077, 39125, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_66 :
    pcp079_odBoxOk 5
      ⟨39125, 41173, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_67 :
    pcp079_odBoxOk 5
      ⟨41173, 43221, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_68 :
    pcp079_odBoxOk 5
      ⟨43221, 45269, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_69 :
    pcp079_odBoxOk 5
      ⟨90538, 94421, 2048, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp079_od5_s1_70 :
    pcp079_odBoxOk 5
      ⟨94421, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp079_od5_s1_boxes : List OddFastBox :=
  [⟨7399, 7401, 1024, 47, 13, 1, false⟩, ⟨7401, 7405, 1024, 47, 13, 1, false⟩,
   ⟨7405, 7413, 1024, 41, 12, 1, false⟩, ⟨7413, 7429, 1024, 41, 12, 1, false⟩,
   ⟨7429, 7445, 1024, 41, 11, 1, false⟩, ⟨7445, 7477, 1024, 41, 14, 1, false⟩,
   ⟨7477, 7509, 1024, 41, 11, 1, false⟩, ⟨7509, 7541, 1024, 41, 11, 1, false⟩,
   ⟨7541, 7573, 1024, 41, 10, 1, false⟩, ⟨7573, 7605, 1024, 41, 10, 1, false⟩,
   ⟨7605, 7637, 1024, 41, 9, 1, false⟩, ⟨7637, 7701, 1024, 41, 12, 1, false⟩,
   ⟨7701, 7765, 1024, 41, 10, 1, false⟩, ⟨7765, 7829, 1024, 41, 9, 1, false⟩,
   ⟨7829, 7893, 1024, 41, 9, 1, false⟩, ⟨7893, 7957, 1024, 41, 9, 1, false⟩,
   ⟨7957, 8021, 1024, 41, 8, 1, false⟩, ⟨8021, 8085, 1024, 41, 8, 1, false⟩,
   ⟨8085, 8149, 1024, 41, 8, 1, false⟩, ⟨8149, 8277, 1024, 41, 11, 1, false⟩,
   ⟨8277, 8405, 1024, 40, 9, 1, false⟩, ⟨8405, 8533, 1024, 40, 8, 1, false⟩,
   ⟨8533, 8661, 1024, 40, 7, 1, false⟩, ⟨8661, 8789, 1024, 40, 7, 1, false⟩,
   ⟨8789, 8917, 1024, 40, 7, 1, false⟩, ⟨8917, 9045, 1024, 40, 7, 1, false⟩,
   ⟨9045, 9173, 1024, 40, 7, 1, false⟩, ⟨9173, 9301, 1024, 40, 6, 1, false⟩,
   ⟨9301, 9429, 1024, 39, 6, 1, false⟩, ⟨9429, 9685, 1024, 39, 8, 1, false⟩,
   ⟨9685, 9941, 1024, 39, 7, 1, false⟩, ⟨9941, 10197, 1024, 39, 7, 1, false⟩,
   ⟨10197, 10453, 1024, 39, 6, 1, false⟩, ⟨10453, 10709, 1024, 38, 6, 1, false⟩,
   ⟨10709, 10965, 1024, 38, 6, 1, false⟩, ⟨10965, 11221, 1024, 38, 5, 1, false⟩,
   ⟨11221, 11477, 1024, 38, 5, 1, false⟩, ⟨11477, 11733, 1024, 37, 5, 1, false⟩,
   ⟨11733, 11989, 1024, 37, 5, 1, false⟩, ⟨11989, 12501, 1024, 37, 8, 1, false⟩,
   ⟨12501, 13013, 1024, 36, 6, 1, false⟩, ⟨13013, 13525, 1024, 36, 6, 1, false⟩,
   ⟨13525, 14037, 1024, 35, 5, 1, false⟩, ⟨14037, 14549, 1024, 35, 5, 1, false⟩,
   ⟨14549, 15061, 1024, 34, 5, 1, false⟩, ⟨15061, 15573, 1024, 34, 5, 1, false⟩,
   ⟨15573, 16085, 1024, 33, 5, 1, false⟩, ⟨16085, 16597, 1024, 33, 4, 1, false⟩,
   ⟨16597, 17109, 1024, 32, 6, 0, false⟩, ⟨17109, 17621, 1024, 32, 5, 0, false⟩,
   ⟨17621, 18645, 1024, 31, 7, 1, false⟩, ⟨18645, 19669, 1024, 30, 6, 1, false⟩,
   ⟨19669, 20693, 1024, 29, 7, 0, false⟩, ⟨20693, 21717, 1024, 28, 5, 0, false⟩,
   ⟨21717, 22741, 1024, 27, 5, 0, false⟩, ⟨22741, 23765, 1024, 26, 5, 0, false⟩,
   ⟨23765, 24789, 1024, 25, 4, 0, false⟩, ⟨24789, 25813, 1024, 24, 4, 0, false⟩,
   ⟨25813, 26837, 1024, 23, 4, 0, false⟩, ⟨26837, 27861, 1024, 22, 4, 0, false⟩,
   ⟨27861, 28885, 1024, 21, 4, 0, false⟩, ⟨28885, 30933, 1024, 20, 6, 1, false⟩,
   ⟨30933, 32981, 1024, 18, 6, 0, false⟩, ⟨32981, 35029, 1024, 16, 5, 0, false⟩,
   ⟨35029, 37077, 1024, 14, 5, 0, false⟩, ⟨37077, 39125, 1024, 12, 5, 0, false⟩,
   ⟨39125, 41173, 1024, 10, 4, 0, false⟩, ⟨41173, 43221, 1024, 8, 4, 0, false⟩,
   ⟨43221, 45269, 1024, 6, 4, 0, false⟩, ⟨90538, 94421, 2048, 4, 3, 0, false⟩,
   ⟨94421, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp079_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp079_pPos pcp079_pNeg pcp079_pPosCol pcp079_pNegCol
      1021 1024 2615 2635 2000 5 48 1 98304 2048 7399 1024 pcp079_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp079_od5_s1_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp079_od5_s1 :
    OnRect 1021 1024 2615 2635 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp079_alpha 48 1 5
        7399 1024 98304 2048) :=
  pcp079_oddSeg 5 7399 1024 (by decide) 98304 2048 (by decide)
    pcp079_od5_s1_boxes rfl pcp079_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
