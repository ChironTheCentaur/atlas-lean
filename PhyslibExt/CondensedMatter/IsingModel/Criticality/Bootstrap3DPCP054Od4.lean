/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP054Core

/-!
# Parent Odd Continuum Chunk 4 for `[1027/2000,103/200]x[133/100,267/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp054_od4_s0_0 :
    pcp054_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 4, true⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_1 :
    pcp054_odBoxOk 4
      ⟨41, 42, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_2 :
    pcp054_odBoxOk 4
      ⟨42, 43, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_3 :
    pcp054_odBoxOk 4
      ⟨43, 44, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_4 :
    pcp054_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_5 :
    pcp054_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_6 :
    pcp054_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_7 :
    pcp054_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_8 :
    pcp054_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_9 :
    pcp054_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_10 :
    pcp054_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_11 :
    pcp054_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_12 :
    pcp054_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_13 :
    pcp054_odBoxOk 4
      ⟨190, 191, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_14 :
    pcp054_odBoxOk 4
      ⟨382, 383, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_15 :
    pcp054_odBoxOk 4
      ⟨383, 384, 64, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_16 :
    pcp054_odBoxOk 4
      ⟨1536, 1537, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s0_17 :
    pcp054_odBoxOk 4
      ⟨6148, 6149, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
def pcp054_od4_s0_boxes : List OddFastBox :=
  [⟨40, 41, 8, 43, 10, 4, true⟩, ⟨41, 42, 8, 43, 10, 1, true⟩, ⟨42, 43, 8, 43, 10, 1, true⟩,
   ⟨43, 44, 8, 43, 11, 1, true⟩, ⟨88, 89, 16, 43, 9, 1, false⟩, ⟨89, 90, 16, 43, 9, 1, false⟩,
   ⟨90, 91, 16, 43, 9, 1, false⟩, ⟨91, 92, 16, 43, 10, 1, false⟩, ⟨92, 93, 16, 43, 11, 1, false⟩,
   ⟨186, 187, 32, 43, 9, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 10, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 13, 1, false⟩, ⟨382, 383, 64, 43, 12, 1, false⟩,
   ⟨383, 384, 64, 43, 15, 1, false⟩, ⟨1536, 1537, 256, 48, 14, 1, false⟩,
   ⟨6148, 6149, 1024, 48, 14, 1, false⟩]
theorem pcp054_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 4 48 1 6149 1024 40 8 pcp054_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s0_17 <|
  checkOddSegFast_nil (by decide)

theorem pcp054_od4_s0 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 4
        40 8 6149 1024) :=
  pcp054_oddSeg 4 40 8 (by decide) 6149 1024 (by decide)
    pcp054_od4_s0_boxes rfl pcp054_od4_s0_ok

theorem pcp054_od4_s1_0 :
    pcp054_odBoxOk 4
      ⟨6309, 6311, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_1 :
    pcp054_odBoxOk 4
      ⟨6311, 6315, 1024, 48, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_2 :
    pcp054_odBoxOk 4
      ⟨6315, 6323, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_3 :
    pcp054_odBoxOk 4
      ⟨6323, 6339, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_4 :
    pcp054_odBoxOk 4
      ⟨6339, 6371, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_5 :
    pcp054_odBoxOk 4
      ⟨6371, 6403, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_6 :
    pcp054_odBoxOk 4
      ⟨6403, 6435, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_7 :
    pcp054_odBoxOk 4
      ⟨6435, 6467, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_8 :
    pcp054_odBoxOk 4
      ⟨6467, 6531, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_9 :
    pcp054_odBoxOk 4
      ⟨6531, 6595, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_10 :
    pcp054_odBoxOk 4
      ⟨6595, 6659, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_11 :
    pcp054_odBoxOk 4
      ⟨6659, 6723, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_12 :
    pcp054_odBoxOk 4
      ⟨6723, 6787, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_13 :
    pcp054_odBoxOk 4
      ⟨6787, 6851, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_14 :
    pcp054_odBoxOk 4
      ⟨6851, 6915, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_15 :
    pcp054_odBoxOk 4
      ⟨6915, 6979, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_16 :
    pcp054_odBoxOk 4
      ⟨6979, 7107, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_17 :
    pcp054_odBoxOk 4
      ⟨7107, 7235, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_18 :
    pcp054_odBoxOk 4
      ⟨7235, 7363, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_19 :
    pcp054_odBoxOk 4
      ⟨7363, 7491, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_20 :
    pcp054_odBoxOk 4
      ⟨7491, 7619, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_21 :
    pcp054_odBoxOk 4
      ⟨7619, 7747, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_22 :
    pcp054_odBoxOk 4
      ⟨7747, 7875, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_23 :
    pcp054_odBoxOk 4
      ⟨7875, 8003, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_24 :
    pcp054_odBoxOk 4
      ⟨8003, 8131, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_25 :
    pcp054_odBoxOk 4
      ⟨8131, 8259, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_26 :
    pcp054_odBoxOk 4
      ⟨8259, 8387, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_27 :
    pcp054_odBoxOk 4
      ⟨8387, 8515, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_28 :
    pcp054_odBoxOk 4
      ⟨8515, 8643, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_29 :
    pcp054_odBoxOk 4
      ⟨8643, 8771, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_30 :
    pcp054_odBoxOk 4
      ⟨8771, 8899, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_31 :
    pcp054_odBoxOk 4
      ⟨8899, 9027, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_32 :
    pcp054_odBoxOk 4
      ⟨9027, 9155, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_33 :
    pcp054_odBoxOk 4
      ⟨9155, 9283, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_34 :
    pcp054_odBoxOk 4
      ⟨9283, 9411, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_35 :
    pcp054_odBoxOk 4
      ⟨9411, 9539, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_36 :
    pcp054_odBoxOk 4
      ⟨9539, 9667, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_37 :
    pcp054_odBoxOk 4
      ⟨9667, 9795, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_38 :
    pcp054_odBoxOk 4
      ⟨9795, 9923, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_39 :
    pcp054_odBoxOk 4
      ⟨9923, 10051, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_40 :
    pcp054_odBoxOk 4
      ⟨10051, 10179, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_41 :
    pcp054_odBoxOk 4
      ⟨10179, 10307, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_42 :
    pcp054_odBoxOk 4
      ⟨10307, 10435, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_43 :
    pcp054_odBoxOk 4
      ⟨10435, 10563, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_44 :
    pcp054_odBoxOk 4
      ⟨10563, 10691, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_45 :
    pcp054_odBoxOk 4
      ⟨10691, 10819, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_46 :
    pcp054_odBoxOk 4
      ⟨10819, 11075, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_47 :
    pcp054_odBoxOk 4
      ⟨11075, 11331, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_48 :
    pcp054_odBoxOk 4
      ⟨11331, 11587, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_49 :
    pcp054_odBoxOk 4
      ⟨11587, 11843, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_50 :
    pcp054_odBoxOk 4
      ⟨11843, 12099, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_51 :
    pcp054_odBoxOk 4
      ⟨12099, 12355, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_52 :
    pcp054_odBoxOk 4
      ⟨12355, 12611, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_53 :
    pcp054_odBoxOk 4
      ⟨12611, 12867, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_54 :
    pcp054_odBoxOk 4
      ⟨12867, 13123, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_55 :
    pcp054_odBoxOk 4
      ⟨13123, 13379, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_56 :
    pcp054_odBoxOk 4
      ⟨13379, 13635, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_57 :
    pcp054_odBoxOk 4
      ⟨13635, 13891, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_58 :
    pcp054_odBoxOk 4
      ⟨13891, 14147, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_59 :
    pcp054_odBoxOk 4
      ⟨14147, 14403, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_60 :
    pcp054_odBoxOk 4
      ⟨14403, 14659, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_61 :
    pcp054_odBoxOk 4
      ⟨14659, 14915, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_62 :
    pcp054_odBoxOk 4
      ⟨14915, 15171, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_63 :
    pcp054_odBoxOk 4
      ⟨15171, 15427, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_64 :
    pcp054_odBoxOk 4
      ⟨15427, 15939, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_65 :
    pcp054_odBoxOk 4
      ⟨15939, 16451, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_66 :
    pcp054_odBoxOk 4
      ⟨16451, 16963, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_67 :
    pcp054_odBoxOk 4
      ⟨16963, 17475, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_68 :
    pcp054_odBoxOk 4
      ⟨17475, 17987, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_69 :
    pcp054_odBoxOk 4
      ⟨17987, 18499, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_70 :
    pcp054_odBoxOk 4
      ⟨18499, 19011, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_71 :
    pcp054_odBoxOk 4
      ⟨19011, 19523, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_72 :
    pcp054_odBoxOk 4
      ⟨19523, 20035, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_73 :
    pcp054_odBoxOk 4
      ⟨20035, 20547, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_74 :
    pcp054_odBoxOk 4
      ⟨20547, 21059, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_75 :
    pcp054_odBoxOk 4
      ⟨21059, 21571, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_76 :
    pcp054_odBoxOk 4
      ⟨21571, 22083, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_77 :
    pcp054_odBoxOk 4
      ⟨22083, 23107, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_78 :
    pcp054_odBoxOk 4
      ⟨23107, 24131, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_79 :
    pcp054_odBoxOk 4
      ⟨24131, 25155, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_80 :
    pcp054_odBoxOk 4
      ⟨25155, 26179, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_81 :
    pcp054_odBoxOk 4
      ⟨26179, 27203, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_82 :
    pcp054_odBoxOk 4
      ⟨27203, 28227, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_83 :
    pcp054_odBoxOk 4
      ⟨28227, 29251, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_84 :
    pcp054_odBoxOk 4
      ⟨29251, 30275, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_85 :
    pcp054_odBoxOk 4
      ⟨30275, 31299, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_86 :
    pcp054_odBoxOk 4
      ⟨31299, 32323, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_87 :
    pcp054_odBoxOk 4
      ⟨32323, 33347, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_88 :
    pcp054_odBoxOk 4
      ⟨33347, 34371, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_89 :
    pcp054_odBoxOk 4
      ⟨34371, 36419, 1024, 15, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_90 :
    pcp054_odBoxOk 4
      ⟨36419, 38467, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_91 :
    pcp054_odBoxOk 4
      ⟨38467, 40515, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_92 :
    pcp054_odBoxOk 4
      ⟨40515, 42563, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_93 :
    pcp054_odBoxOk 4
      ⟨42563, 44611, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_94 :
    pcp054_odBoxOk 4
      ⟨44611, 46659, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp054_od4_s1_95 :
    pcp054_odBoxOk 4
      ⟨46659, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp054_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6309, 6311, 1024, 48, 11, 1, false⟩, ⟨6311, 6315, 1024, 48, 11, 1, false⟩,
   ⟨6315, 6323, 1024, 42, 11, 1, false⟩, ⟨6323, 6339, 1024, 42, 11, 1, false⟩,
   ⟨6339, 6371, 1024, 42, 12, 1, false⟩, ⟨6371, 6403, 1024, 42, 11, 1, false⟩,
   ⟨6403, 6435, 1024, 42, 10, 1, false⟩, ⟨6435, 6467, 1024, 42, 9, 1, false⟩,
   ⟨6467, 6531, 1024, 42, 12, 1, false⟩, ⟨6531, 6595, 1024, 42, 10, 1, false⟩,
   ⟨6595, 6659, 1024, 42, 9, 1, false⟩, ⟨6659, 6723, 1024, 42, 9, 1, false⟩,
   ⟨6723, 6787, 1024, 42, 8, 1, false⟩, ⟨6787, 6851, 1024, 42, 8, 1, false⟩,
   ⟨6851, 6915, 1024, 42, 8, 1, false⟩, ⟨6915, 6979, 1024, 42, 7, 1, false⟩,
   ⟨6979, 7107, 1024, 42, 11, 1, false⟩, ⟨7107, 7235, 1024, 42, 9, 1, false⟩,
   ⟨7235, 7363, 1024, 41, 8, 1, false⟩, ⟨7363, 7491, 1024, 41, 8, 1, false⟩,
   ⟨7491, 7619, 1024, 41, 7, 1, false⟩, ⟨7619, 7747, 1024, 41, 7, 1, false⟩,
   ⟨7747, 7875, 1024, 41, 7, 1, false⟩, ⟨7875, 8003, 1024, 41, 7, 1, false⟩,
   ⟨8003, 8131, 1024, 41, 7, 1, false⟩, ⟨8131, 8259, 1024, 41, 7, 1, false⟩,
   ⟨8259, 8387, 1024, 40, 7, 1, false⟩, ⟨8387, 8515, 1024, 40, 7, 1, false⟩,
   ⟨8515, 8643, 1024, 40, 7, 1, false⟩, ⟨8643, 8771, 1024, 40, 7, 1, false⟩,
   ⟨8771, 8899, 1024, 40, 7, 1, false⟩, ⟨8899, 9027, 1024, 40, 7, 1, false⟩,
   ⟨9027, 9155, 1024, 40, 7, 1, false⟩, ⟨9155, 9283, 1024, 40, 6, 1, false⟩,
   ⟨9283, 9411, 1024, 39, 6, 1, false⟩, ⟨9411, 9539, 1024, 39, 6, 1, false⟩,
   ⟨9539, 9667, 1024, 39, 6, 1, false⟩, ⟨9667, 9795, 1024, 39, 6, 1, false⟩,
   ⟨9795, 9923, 1024, 39, 6, 1, false⟩, ⟨9923, 10051, 1024, 39, 6, 1, false⟩,
   ⟨10051, 10179, 1024, 39, 6, 1, false⟩, ⟨10179, 10307, 1024, 39, 6, 1, false⟩,
   ⟨10307, 10435, 1024, 38, 6, 1, false⟩, ⟨10435, 10563, 1024, 38, 6, 1, false⟩,
   ⟨10563, 10691, 1024, 38, 6, 1, false⟩, ⟨10691, 10819, 1024, 38, 5, 1, false⟩,
   ⟨10819, 11075, 1024, 38, 9, 1, false⟩, ⟨11075, 11331, 1024, 38, 8, 1, false⟩,
   ⟨11331, 11587, 1024, 37, 7, 1, false⟩, ⟨11587, 11843, 1024, 37, 7, 1, false⟩,
   ⟨11843, 12099, 1024, 37, 7, 1, false⟩, ⟨12099, 12355, 1024, 37, 7, 1, false⟩,
   ⟨12355, 12611, 1024, 36, 6, 1, false⟩, ⟨12611, 12867, 1024, 36, 6, 1, false⟩,
   ⟨12867, 13123, 1024, 36, 6, 1, false⟩, ⟨13123, 13379, 1024, 36, 5, 1, false⟩,
   ⟨13379, 13635, 1024, 35, 5, 1, false⟩, ⟨13635, 13891, 1024, 35, 5, 1, false⟩,
   ⟨13891, 14147, 1024, 35, 5, 1, false⟩, ⟨14147, 14403, 1024, 35, 5, 1, false⟩]
def pcp054_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨14403, 14659, 1024, 34, 5, 1, false⟩, ⟨14659, 14915, 1024, 34, 5, 1, false⟩,
   ⟨14915, 15171, 1024, 34, 5, 1, false⟩, ⟨15171, 15427, 1024, 34, 5, 1, false⟩,
   ⟨15427, 15939, 1024, 33, 7, 1, false⟩, ⟨15939, 16451, 1024, 33, 6, 1, false⟩,
   ⟨16451, 16963, 1024, 32, 6, 1, false⟩, ⟨16963, 17475, 1024, 32, 5, 1, false⟩,
   ⟨17475, 17987, 1024, 31, 5, 1, false⟩, ⟨17987, 18499, 1024, 31, 5, 1, false⟩,
   ⟨18499, 19011, 1024, 30, 5, 1, false⟩, ⟨19011, 19523, 1024, 30, 5, 1, false⟩,
   ⟨19523, 20035, 1024, 29, 6, 0, false⟩, ⟨20035, 20547, 1024, 29, 5, 0, false⟩,
   ⟨20547, 21059, 1024, 28, 5, 0, false⟩, ⟨21059, 21571, 1024, 28, 5, 0, false⟩,
   ⟨21571, 22083, 1024, 27, 5, 0, false⟩, ⟨22083, 23107, 1024, 27, 6, 1, false⟩,
   ⟨23107, 24131, 1024, 26, 5, 1, false⟩, ⟨24131, 25155, 1024, 25, 6, 0, false⟩,
   ⟨25155, 26179, 1024, 24, 5, 0, false⟩, ⟨26179, 27203, 1024, 23, 5, 0, false⟩,
   ⟨27203, 28227, 1024, 22, 5, 0, false⟩, ⟨28227, 29251, 1024, 21, 5, 0, false⟩,
   ⟨29251, 30275, 1024, 20, 4, 0, false⟩, ⟨30275, 31299, 1024, 19, 4, 0, false⟩,
   ⟨31299, 32323, 1024, 18, 4, 0, false⟩, ⟨32323, 33347, 1024, 17, 4, 0, false⟩,
   ⟨33347, 34371, 1024, 16, 4, 0, false⟩, ⟨34371, 36419, 1024, 15, 7, 1, false⟩,
   ⟨36419, 38467, 1024, 13, 6, 0, false⟩, ⟨38467, 40515, 1024, 11, 5, 0, false⟩,
   ⟨40515, 42563, 1024, 9, 5, 0, false⟩, ⟨42563, 44611, 1024, 7, 5, 0, false⟩,
   ⟨44611, 46659, 1024, 5, 4, 0, false⟩, ⟨46659, 49152, 1024, 3, 3, 0, false⟩]
def pcp054_od4_s1_boxes : List OddFastBox :=
  pcp054_od4_s1_boxes_c0 ++ pcp054_od4_s1_boxes_c1
private theorem pcp054_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 4 48 1 49152 1024
      14403 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 4 48 1 49152 1024
      6309 1024 (pcp054_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_59 <|
  hr
private theorem pcp054_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 4 48 1 49152 1024
      14403 1024 pcp054_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp054_od4_s1_95 <|
  checkOddSegFast_nil (by decide)
theorem pcp054_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp054_pPos pcp054_pNeg pcp054_pPosCol pcp054_pNegCol
      1027 1030 2660 2670 2000 4 48 1 49152 1024
      6309 1024 pcp054_od4_s1_boxes = true :=
  pcp054_od4_s1_ok_s0 <|
  pcp054_od4_s1_ok_last

theorem pcp054_od4_s1 :
    OnRect 1027 1030 2660 2670 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp054_alpha 48 1 4
        6309 1024 49152 1024) :=
  pcp054_oddSeg 4 6309 1024 (by decide) 49152 1024 (by decide)
    pcp054_od4_s1_boxes rfl pcp054_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
