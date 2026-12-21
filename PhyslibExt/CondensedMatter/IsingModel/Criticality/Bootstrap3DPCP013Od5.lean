/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_od5_s0_0 :
    pcp013_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_1 :
    pcp013_odBoxOk 5
      ⟨97, 98, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_2 :
    pcp013_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_3 :
    pcp013_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_4 :
    pcp013_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_5 :
    pcp013_odBoxOk 5
      ⟨199, 200, 32, 42, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_6 :
    pcp013_odBoxOk 5
      ⟨400, 401, 64, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_7 :
    pcp013_odBoxOk 5
      ⟨1604, 1605, 256, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp013_od5_s0_8 :
    pcp013_odBoxOk 5
      ⟨6420, 6421, 1024, 48, 14, 4, true⟩ = true := by
  decide +kernel
def pcp013_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 11, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨199, 200, 32, 42, 15, 5, true⟩, ⟨400, 401, 64, 42, 14, 4, true⟩,
   ⟨1604, 1605, 256, 48, 14, 4, true⟩, ⟨6420, 6421, 1024, 48, 14, 4, true⟩]
theorem pcp013_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 5 48 1 6421 1024 96 16 pcp013_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od5_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 5
        96 16 6421 1024) :=
  pcp013_oddSeg 5 96 16 (by decide) 6421 1024 (by decide)
    pcp013_od5_s0_boxes rfl pcp013_od5_s0_ok

theorem pcp013_od5_s1_0 :
    pcp013_odBoxOk 5
      ⟨6869, 6871, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_1 :
    pcp013_odBoxOk 5
      ⟨6871, 6875, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_2 :
    pcp013_odBoxOk 5
      ⟨6875, 6879, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_3 :
    pcp013_odBoxOk 5
      ⟨6879, 6883, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_4 :
    pcp013_odBoxOk 5
      ⟨6883, 6887, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_5 :
    pcp013_odBoxOk 5
      ⟨6887, 6891, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_6 :
    pcp013_odBoxOk 5
      ⟨6891, 6895, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_7 :
    pcp013_odBoxOk 5
      ⟨6895, 6899, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_8 :
    pcp013_odBoxOk 5
      ⟨6899, 6901, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_9 :
    pcp013_odBoxOk 5
      ⟨6901, 6903, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_10 :
    pcp013_odBoxOk 5
      ⟨6903, 6905, 1024, 48, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_11 :
    pcp013_odBoxOk 5
      ⟨6905, 6907, 1024, 48, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_12 :
    pcp013_odBoxOk 5
      ⟨6907, 6908, 1024, 48, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s1_13 :
    pcp013_odBoxOk 5
      ⟨6908, 6909, 1024, 48, 20, 2, false⟩ = true := by
  decide +kernel
def pcp013_od5_s1_boxes : List OddFastBox :=
  [⟨6869, 6871, 1024, 48, 16, 1, false⟩, ⟨6871, 6875, 1024, 48, 16, 2, false⟩,
   ⟨6875, 6879, 1024, 48, 17, 1, false⟩, ⟨6879, 6883, 1024, 48, 16, 1, false⟩,
   ⟨6883, 6887, 1024, 48, 16, 1, false⟩, ⟨6887, 6891, 1024, 48, 16, 1, false⟩,
   ⟨6891, 6895, 1024, 48, 17, 1, false⟩, ⟨6895, 6899, 1024, 48, 16, 2, false⟩,
   ⟨6899, 6901, 1024, 48, 16, 1, false⟩, ⟨6901, 6903, 1024, 48, 17, 1, false⟩,
   ⟨6903, 6905, 1024, 48, 16, 2, false⟩, ⟨6905, 6907, 1024, 48, 18, 2, false⟩,
   ⟨6907, 6908, 1024, 48, 17, 2, false⟩, ⟨6908, 6909, 1024, 48, 20, 2, false⟩]
theorem pcp013_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 5 48 1 6909 1024 6869 1024 pcp013_od5_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s1_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od5_s1 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 5
        6869 1024 6909 1024) :=
  pcp013_oddSeg 5 6869 1024 (by decide) 6909 1024 (by decide)
    pcp013_od5_s1_boxes rfl pcp013_od5_s1_ok

theorem pcp013_od5_s2_0 :
    pcp013_odBoxOk 5
      ⟨7501, 7503, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_1 :
    pcp013_odBoxOk 5
      ⟨7503, 7507, 1024, 47, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_2 :
    pcp013_odBoxOk 5
      ⟨7507, 7515, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_3 :
    pcp013_odBoxOk 5
      ⟨7515, 7531, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_4 :
    pcp013_odBoxOk 5
      ⟨7531, 7547, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_5 :
    pcp013_odBoxOk 5
      ⟨7547, 7579, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_6 :
    pcp013_odBoxOk 5
      ⟨7579, 7611, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_7 :
    pcp013_odBoxOk 5
      ⟨7611, 7643, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_8 :
    pcp013_odBoxOk 5
      ⟨7643, 7675, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_9 :
    pcp013_odBoxOk 5
      ⟨7675, 7707, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_10 :
    pcp013_odBoxOk 5
      ⟨7707, 7771, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_11 :
    pcp013_odBoxOk 5
      ⟨7771, 7835, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_12 :
    pcp013_odBoxOk 5
      ⟨7835, 7899, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_13 :
    pcp013_odBoxOk 5
      ⟨7899, 7963, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_14 :
    pcp013_odBoxOk 5
      ⟨7963, 8027, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_15 :
    pcp013_odBoxOk 5
      ⟨8027, 8091, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_16 :
    pcp013_odBoxOk 5
      ⟨8091, 8155, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_17 :
    pcp013_odBoxOk 5
      ⟨8155, 8283, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_18 :
    pcp013_odBoxOk 5
      ⟨8283, 8411, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_19 :
    pcp013_odBoxOk 5
      ⟨8411, 8539, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_20 :
    pcp013_odBoxOk 5
      ⟨8539, 8667, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_21 :
    pcp013_odBoxOk 5
      ⟨8667, 8795, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_22 :
    pcp013_odBoxOk 5
      ⟨8795, 8923, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_23 :
    pcp013_odBoxOk 5
      ⟨8923, 9051, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_24 :
    pcp013_odBoxOk 5
      ⟨9051, 9179, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_25 :
    pcp013_odBoxOk 5
      ⟨9179, 9307, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_26 :
    pcp013_odBoxOk 5
      ⟨9307, 9435, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_27 :
    pcp013_odBoxOk 5
      ⟨9435, 9691, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_28 :
    pcp013_odBoxOk 5
      ⟨9691, 9947, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_29 :
    pcp013_odBoxOk 5
      ⟨9947, 10203, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_30 :
    pcp013_odBoxOk 5
      ⟨10203, 10459, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_31 :
    pcp013_odBoxOk 5
      ⟨10459, 10715, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_32 :
    pcp013_odBoxOk 5
      ⟨10715, 10971, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_33 :
    pcp013_odBoxOk 5
      ⟨10971, 11227, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_34 :
    pcp013_odBoxOk 5
      ⟨11227, 11483, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_35 :
    pcp013_odBoxOk 5
      ⟨11483, 11739, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_36 :
    pcp013_odBoxOk 5
      ⟨11739, 11995, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_37 :
    pcp013_odBoxOk 5
      ⟨11995, 12251, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_38 :
    pcp013_odBoxOk 5
      ⟨12251, 12507, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_39 :
    pcp013_odBoxOk 5
      ⟨12507, 12763, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_40 :
    pcp013_odBoxOk 5
      ⟨12763, 13019, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_41 :
    pcp013_odBoxOk 5
      ⟨13019, 13531, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_42 :
    pcp013_odBoxOk 5
      ⟨13531, 14043, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_43 :
    pcp013_odBoxOk 5
      ⟨14043, 14555, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_44 :
    pcp013_odBoxOk 5
      ⟨14555, 15067, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_45 :
    pcp013_odBoxOk 5
      ⟨15067, 15579, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_46 :
    pcp013_odBoxOk 5
      ⟨15579, 16091, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_47 :
    pcp013_odBoxOk 5
      ⟨16091, 16603, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_48 :
    pcp013_odBoxOk 5
      ⟨16603, 17115, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_49 :
    pcp013_odBoxOk 5
      ⟨17115, 17627, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_50 :
    pcp013_odBoxOk 5
      ⟨17627, 18139, 1024, 31, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_51 :
    pcp013_odBoxOk 5
      ⟨18139, 18651, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_52 :
    pcp013_odBoxOk 5
      ⟨18651, 19675, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_53 :
    pcp013_odBoxOk 5
      ⟨19675, 20699, 1024, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_54 :
    pcp013_odBoxOk 5
      ⟨20699, 21723, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_55 :
    pcp013_odBoxOk 5
      ⟨21723, 22747, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_56 :
    pcp013_odBoxOk 5
      ⟨22747, 23771, 1024, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_57 :
    pcp013_odBoxOk 5
      ⟨23771, 24795, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_58 :
    pcp013_odBoxOk 5
      ⟨24795, 25819, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_59 :
    pcp013_odBoxOk 5
      ⟨25819, 26843, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_60 :
    pcp013_odBoxOk 5
      ⟨26843, 28891, 1024, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_61 :
    pcp013_odBoxOk 5
      ⟨28891, 30939, 1024, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_62 :
    pcp013_odBoxOk 5
      ⟨30939, 32987, 1024, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_63 :
    pcp013_odBoxOk 5
      ⟨32987, 35035, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_64 :
    pcp013_odBoxOk 5
      ⟨35035, 37083, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_65 :
    pcp013_odBoxOk 5
      ⟨37083, 39131, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_66 :
    pcp013_odBoxOk 5
      ⟨39131, 41179, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_67 :
    pcp013_odBoxOk 5
      ⟨41179, 45275, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od5_s2_68 :
    pcp013_odBoxOk 5
      ⟨45275, 49152, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp013_od5_s2_boxes : List OddFastBox :=
  [⟨7501, 7503, 1024, 47, 13, 1, false⟩, ⟨7503, 7507, 1024, 47, 13, 1, false⟩,
   ⟨7507, 7515, 1024, 41, 12, 1, false⟩, ⟨7515, 7531, 1024, 41, 12, 1, false⟩,
   ⟨7531, 7547, 1024, 41, 12, 1, false⟩, ⟨7547, 7579, 1024, 41, 12, 1, false⟩,
   ⟨7579, 7611, 1024, 41, 11, 1, false⟩, ⟨7611, 7643, 1024, 41, 10, 1, false⟩,
   ⟨7643, 7675, 1024, 41, 10, 1, false⟩, ⟨7675, 7707, 1024, 41, 10, 1, false⟩,
   ⟨7707, 7771, 1024, 41, 12, 1, false⟩, ⟨7771, 7835, 1024, 41, 10, 1, false⟩,
   ⟨7835, 7899, 1024, 41, 10, 1, false⟩, ⟨7899, 7963, 1024, 41, 9, 1, false⟩,
   ⟨7963, 8027, 1024, 41, 9, 1, false⟩, ⟨8027, 8091, 1024, 41, 8, 1, false⟩,
   ⟨8091, 8155, 1024, 41, 8, 1, false⟩, ⟨8155, 8283, 1024, 41, 11, 1, false⟩,
   ⟨8283, 8411, 1024, 40, 9, 1, false⟩, ⟨8411, 8539, 1024, 40, 8, 1, false⟩,
   ⟨8539, 8667, 1024, 40, 8, 1, false⟩, ⟨8667, 8795, 1024, 40, 8, 1, false⟩,
   ⟨8795, 8923, 1024, 40, 8, 1, false⟩, ⟨8923, 9051, 1024, 40, 7, 1, false⟩,
   ⟨9051, 9179, 1024, 40, 7, 1, false⟩, ⟨9179, 9307, 1024, 40, 7, 1, false⟩,
   ⟨9307, 9435, 1024, 39, 6, 1, false⟩, ⟨9435, 9691, 1024, 39, 9, 1, false⟩,
   ⟨9691, 9947, 1024, 39, 8, 1, false⟩, ⟨9947, 10203, 1024, 39, 8, 1, false⟩,
   ⟨10203, 10459, 1024, 39, 7, 1, false⟩, ⟨10459, 10715, 1024, 38, 7, 1, false⟩,
   ⟨10715, 10971, 1024, 38, 6, 1, false⟩, ⟨10971, 11227, 1024, 38, 6, 1, false⟩,
   ⟨11227, 11483, 1024, 38, 6, 1, false⟩, ⟨11483, 11739, 1024, 37, 6, 1, false⟩,
   ⟨11739, 11995, 1024, 37, 6, 1, false⟩, ⟨11995, 12251, 1024, 37, 6, 1, false⟩,
   ⟨12251, 12507, 1024, 37, 6, 1, false⟩, ⟨12507, 12763, 1024, 36, 6, 1, false⟩,
   ⟨12763, 13019, 1024, 36, 6, 1, false⟩, ⟨13019, 13531, 1024, 36, 9, 1, false⟩,
   ⟨13531, 14043, 1024, 35, 7, 1, false⟩, ⟨14043, 14555, 1024, 35, 7, 1, false⟩,
   ⟨14555, 15067, 1024, 34, 6, 1, false⟩, ⟨15067, 15579, 1024, 34, 6, 1, false⟩,
   ⟨15579, 16091, 1024, 33, 6, 1, false⟩, ⟨16091, 16603, 1024, 33, 6, 1, false⟩,
   ⟨16603, 17115, 1024, 32, 6, 1, false⟩, ⟨17115, 17627, 1024, 32, 5, 1, false⟩,
   ⟨17627, 18139, 1024, 31, 7, 0, false⟩, ⟨18139, 18651, 1024, 31, 6, 0, false⟩,
   ⟨18651, 19675, 1024, 30, 7, 1, false⟩, ⟨19675, 20699, 1024, 29, 6, 1, false⟩,
   ⟨20699, 21723, 1024, 28, 6, 0, false⟩, ⟨21723, 22747, 1024, 27, 6, 0, false⟩,
   ⟨22747, 23771, 1024, 26, 6, 0, false⟩, ⟨23771, 24795, 1024, 25, 5, 0, false⟩,
   ⟨24795, 25819, 1024, 24, 5, 0, false⟩, ⟨25819, 26843, 1024, 23, 5, 0, false⟩,
   ⟨26843, 28891, 1024, 22, 7, 0, false⟩, ⟨28891, 30939, 1024, 20, 6, 0, false⟩,
   ⟨30939, 32987, 1024, 18, 6, 0, false⟩, ⟨32987, 35035, 1024, 16, 5, 0, false⟩,
   ⟨35035, 37083, 1024, 14, 5, 0, false⟩, ⟨37083, 39131, 1024, 12, 5, 0, false⟩,
   ⟨39131, 41179, 1024, 10, 5, 0, false⟩, ⟨41179, 45275, 1024, 8, 6, 0, false⟩,
   ⟨45275, 49152, 1024, 4, 4, 0, false⟩]
theorem pcp013_od5_s2_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 5 48 1 49152 1024 7501 1024 pcp013_od5_s2_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od5_s2_68 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od5_s2 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 5
        7501 1024 49152 1024) :=
  pcp013_oddSeg 5 7501 1024 (by decide) 49152 1024 (by decide)
    pcp013_od5_s2_boxes rfl pcp013_od5_s2_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
