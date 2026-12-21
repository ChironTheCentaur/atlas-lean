/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP097Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[61/50,491/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp097_od2_s0_0 :
    pcp097_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_1 :
    pcp097_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_2 :
    pcp097_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_3 :
    pcp097_odBoxOk 2
      ⟨102, 103, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_4 :
    pcp097_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_5 :
    pcp097_odBoxOk 2
      ⟨104, 105, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_6 :
    pcp097_odBoxOk 2
      ⟨210, 211, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_7 :
    pcp097_odBoxOk 2
      ⟨422, 423, 128, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_8 :
    pcp097_odBoxOk 2
      ⟨846, 847, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp097_od2_s0_9 :
    pcp097_odBoxOk 2
      ⟨3388, 3389, 1024, 51, 18, 4, true⟩ = true := by
  decide +kernel
def pcp097_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 13, 1, true⟩,
   ⟨102, 103, 32, 45, 12, 1, true⟩, ⟨103, 104, 32, 45, 13, 1, true⟩,
   ⟨104, 105, 32, 45, 14, 1, true⟩, ⟨210, 211, 64, 45, 15, 1, true⟩,
   ⟨422, 423, 128, 45, 14, 4, true⟩, ⟨846, 847, 256, 51, 15, 4, true⟩,
   ⟨3388, 3389, 1024, 51, 18, 4, true⟩]
theorem pcp097_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 2 48 1 3389 1024 48 16 pcp097_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp097_od2_s0 :
    OnRect 1024 1027 2440 2455 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp097_alpha 48 1 2
        48 16 3389 1024) :=
  pcp097_oddSeg 2 48 16 (by decide) 3389 1024 (by decide)
    pcp097_od2_s0_boxes rfl pcp097_od2_s0_ok

theorem pcp097_od2_s1_0 :
    pcp097_odBoxOk 2
      ⟨3885, 3887, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_1 :
    pcp097_odBoxOk 2
      ⟨3887, 3891, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_2 :
    pcp097_odBoxOk 2
      ⟨3891, 3899, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_3 :
    pcp097_odBoxOk 2
      ⟨3899, 3915, 1024, 45, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_4 :
    pcp097_odBoxOk 2
      ⟨3915, 3931, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_5 :
    pcp097_odBoxOk 2
      ⟨3931, 3947, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_6 :
    pcp097_odBoxOk 2
      ⟨3947, 3963, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_7 :
    pcp097_odBoxOk 2
      ⟨3963, 3979, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_8 :
    pcp097_odBoxOk 2
      ⟨3979, 3995, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_9 :
    pcp097_odBoxOk 2
      ⟨3995, 4011, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_10 :
    pcp097_odBoxOk 2
      ⟨4011, 4027, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_11 :
    pcp097_odBoxOk 2
      ⟨4027, 4059, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_12 :
    pcp097_odBoxOk 2
      ⟨4059, 4091, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_13 :
    pcp097_odBoxOk 2
      ⟨4091, 4123, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_14 :
    pcp097_odBoxOk 2
      ⟨4123, 4155, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_15 :
    pcp097_odBoxOk 2
      ⟨4155, 4187, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_16 :
    pcp097_odBoxOk 2
      ⟨4187, 4219, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_17 :
    pcp097_odBoxOk 2
      ⟨4219, 4251, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_18 :
    pcp097_odBoxOk 2
      ⟨4251, 4283, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_19 :
    pcp097_odBoxOk 2
      ⟨4283, 4315, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_20 :
    pcp097_odBoxOk 2
      ⟨4315, 4331, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_21 :
    pcp097_odBoxOk 2
      ⟨4331, 4347, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_22 :
    pcp097_odBoxOk 2
      ⟨4347, 4363, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_23 :
    pcp097_odBoxOk 2
      ⟨4363, 4379, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_24 :
    pcp097_odBoxOk 2
      ⟨4379, 4395, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_25 :
    pcp097_odBoxOk 2
      ⟨4395, 4411, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_26 :
    pcp097_odBoxOk 2
      ⟨4411, 4427, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_27 :
    pcp097_odBoxOk 2
      ⟨4427, 4443, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_28 :
    pcp097_odBoxOk 2
      ⟨4443, 4459, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_29 :
    pcp097_odBoxOk 2
      ⟨4459, 4475, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_30 :
    pcp097_odBoxOk 2
      ⟨4475, 4507, 1024, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_31 :
    pcp097_odBoxOk 2
      ⟨4507, 4539, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_32 :
    pcp097_odBoxOk 2
      ⟨4539, 4571, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_33 :
    pcp097_odBoxOk 2
      ⟨4571, 4603, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_34 :
    pcp097_odBoxOk 2
      ⟨4603, 4635, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_35 :
    pcp097_odBoxOk 2
      ⟨4635, 4667, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_36 :
    pcp097_odBoxOk 2
      ⟨4667, 4699, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_37 :
    pcp097_odBoxOk 2
      ⟨4699, 4731, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_38 :
    pcp097_odBoxOk 2
      ⟨4731, 4763, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_39 :
    pcp097_odBoxOk 2
      ⟨4763, 4795, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_40 :
    pcp097_odBoxOk 2
      ⟨4795, 4827, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_41 :
    pcp097_odBoxOk 2
      ⟨4827, 4891, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_42 :
    pcp097_odBoxOk 2
      ⟨4891, 4955, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_43 :
    pcp097_odBoxOk 2
      ⟨4955, 5019, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_44 :
    pcp097_odBoxOk 2
      ⟨5019, 5083, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_45 :
    pcp097_odBoxOk 2
      ⟨5083, 5147, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_46 :
    pcp097_odBoxOk 2
      ⟨5147, 5211, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_47 :
    pcp097_odBoxOk 2
      ⟨5211, 5275, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_48 :
    pcp097_odBoxOk 2
      ⟨5275, 5339, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_49 :
    pcp097_odBoxOk 2
      ⟨5339, 5467, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_50 :
    pcp097_odBoxOk 2
      ⟨5467, 5595, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_51 :
    pcp097_odBoxOk 2
      ⟨5595, 5723, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_52 :
    pcp097_odBoxOk 2
      ⟨5723, 5851, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_53 :
    pcp097_odBoxOk 2
      ⟨5851, 5979, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_54 :
    pcp097_odBoxOk 2
      ⟨5979, 6107, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_55 :
    pcp097_odBoxOk 2
      ⟨6107, 6235, 1024, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_56 :
    pcp097_odBoxOk 2
      ⟨6235, 6363, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_57 :
    pcp097_odBoxOk 2
      ⟨6363, 6491, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_58 :
    pcp097_odBoxOk 2
      ⟨6491, 6747, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_59 :
    pcp097_odBoxOk 2
      ⟨6747, 7003, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_60 :
    pcp097_odBoxOk 2
      ⟨7003, 7259, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_61 :
    pcp097_odBoxOk 2
      ⟨7259, 7515, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_62 :
    pcp097_odBoxOk 2
      ⟨7515, 7771, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_63 :
    pcp097_odBoxOk 2
      ⟨7771, 8027, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_64 :
    pcp097_odBoxOk 2
      ⟨8027, 8283, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_65 :
    pcp097_odBoxOk 2
      ⟨8283, 8539, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_66 :
    pcp097_odBoxOk 2
      ⟨8539, 8795, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_67 :
    pcp097_odBoxOk 2
      ⟨8795, 9051, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_68 :
    pcp097_odBoxOk 2
      ⟨9051, 9307, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_69 :
    pcp097_odBoxOk 2
      ⟨9307, 9563, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_70 :
    pcp097_odBoxOk 2
      ⟨9563, 9819, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_71 :
    pcp097_odBoxOk 2
      ⟨9819, 10075, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_72 :
    pcp097_odBoxOk 2
      ⟨10075, 10587, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_73 :
    pcp097_odBoxOk 2
      ⟨10587, 11099, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_74 :
    pcp097_odBoxOk 2
      ⟨11099, 11611, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_75 :
    pcp097_odBoxOk 2
      ⟨11611, 12123, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_76 :
    pcp097_odBoxOk 2
      ⟨12123, 12635, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_77 :
    pcp097_odBoxOk 2
      ⟨12635, 13147, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_78 :
    pcp097_odBoxOk 2
      ⟨13147, 13659, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_79 :
    pcp097_odBoxOk 2
      ⟨13659, 14171, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_80 :
    pcp097_odBoxOk 2
      ⟨14171, 14683, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_81 :
    pcp097_odBoxOk 2
      ⟨14683, 15195, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_82 :
    pcp097_odBoxOk 2
      ⟨15195, 15707, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_83 :
    pcp097_odBoxOk 2
      ⟨15707, 16219, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_84 :
    pcp097_odBoxOk 2
      ⟨16219, 16731, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_85 :
    pcp097_odBoxOk 2
      ⟨16731, 17755, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_86 :
    pcp097_odBoxOk 2
      ⟨17755, 18779, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_87 :
    pcp097_odBoxOk 2
      ⟨18779, 19803, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_88 :
    pcp097_odBoxOk 2
      ⟨19803, 20827, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_89 :
    pcp097_odBoxOk 2
      ⟨20827, 21851, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_90 :
    pcp097_odBoxOk 2
      ⟨21851, 22875, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_91 :
    pcp097_odBoxOk 2
      ⟨22875, 23899, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_92 :
    pcp097_odBoxOk 2
      ⟨23899, 24923, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_93 :
    pcp097_odBoxOk 2
      ⟨24923, 25947, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_94 :
    pcp097_odBoxOk 2
      ⟨25947, 26971, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_95 :
    pcp097_odBoxOk 2
      ⟨26971, 27995, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_96 :
    pcp097_odBoxOk 2
      ⟨27995, 30043, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_97 :
    pcp097_odBoxOk 2
      ⟨30043, 32091, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_98 :
    pcp097_odBoxOk 2
      ⟨32091, 34139, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_99 :
    pcp097_odBoxOk 2
      ⟨34139, 36187, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_100 :
    pcp097_odBoxOk 2
      ⟨36187, 38235, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_101 :
    pcp097_odBoxOk 2
      ⟨38235, 40283, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_102 :
    pcp097_odBoxOk 2
      ⟨40283, 42331, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_103 :
    pcp097_odBoxOk 2
      ⟨42331, 44379, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_104 :
    pcp097_odBoxOk 2
      ⟨44379, 46427, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp097_od2_s1_105 :
    pcp097_odBoxOk 2
      ⟨46427, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp097_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨3885, 3887, 1024, 51, 15, 1, false⟩, ⟨3887, 3891, 1024, 51, 15, 1, false⟩,
   ⟨3891, 3899, 1024, 45, 15, 1, false⟩, ⟨3899, 3915, 1024, 45, 18, 1, false⟩,
   ⟨3915, 3931, 1024, 45, 15, 1, false⟩, ⟨3931, 3947, 1024, 45, 14, 1, false⟩,
   ⟨3947, 3963, 1024, 45, 13, 1, false⟩, ⟨3963, 3979, 1024, 45, 13, 1, false⟩,
   ⟨3979, 3995, 1024, 45, 13, 1, false⟩, ⟨3995, 4011, 1024, 45, 13, 1, false⟩,
   ⟨4011, 4027, 1024, 45, 13, 1, false⟩, ⟨4027, 4059, 1024, 45, 17, 1, false⟩,
   ⟨4059, 4091, 1024, 45, 15, 1, false⟩, ⟨4091, 4123, 1024, 45, 14, 1, false⟩,
   ⟨4123, 4155, 1024, 44, 14, 1, false⟩, ⟨4155, 4187, 1024, 44, 14, 1, false⟩,
   ⟨4187, 4219, 1024, 44, 14, 1, false⟩, ⟨4219, 4251, 1024, 44, 14, 1, false⟩,
   ⟨4251, 4283, 1024, 44, 14, 1, false⟩, ⟨4283, 4315, 1024, 44, 15, 1, false⟩,
   ⟨4315, 4331, 1024, 44, 13, 1, false⟩, ⟨4331, 4347, 1024, 44, 13, 1, false⟩,
   ⟨4347, 4363, 1024, 44, 13, 1, false⟩, ⟨4363, 4379, 1024, 44, 13, 1, false⟩,
   ⟨4379, 4395, 1024, 44, 13, 1, false⟩, ⟨4395, 4411, 1024, 44, 13, 1, false⟩,
   ⟨4411, 4427, 1024, 44, 13, 1, false⟩, ⟨4427, 4443, 1024, 44, 13, 1, false⟩,
   ⟨4443, 4459, 1024, 44, 13, 1, false⟩, ⟨4459, 4475, 1024, 44, 13, 1, false⟩,
   ⟨4475, 4507, 1024, 44, 15, 2, false⟩, ⟨4507, 4539, 1024, 44, 15, 1, false⟩,
   ⟨4539, 4571, 1024, 44, 14, 1, false⟩, ⟨4571, 4603, 1024, 44, 13, 1, false⟩,
   ⟨4603, 4635, 1024, 44, 13, 1, false⟩, ⟨4635, 4667, 1024, 44, 12, 1, false⟩,
   ⟨4667, 4699, 1024, 44, 12, 1, false⟩, ⟨4699, 4731, 1024, 44, 11, 1, false⟩,
   ⟨4731, 4763, 1024, 44, 11, 1, false⟩, ⟨4763, 4795, 1024, 44, 11, 1, false⟩,
   ⟨4795, 4827, 1024, 44, 11, 1, false⟩, ⟨4827, 4891, 1024, 44, 13, 1, false⟩,
   ⟨4891, 4955, 1024, 44, 11, 1, false⟩, ⟨4955, 5019, 1024, 44, 11, 1, false⟩,
   ⟨5019, 5083, 1024, 44, 10, 1, false⟩, ⟨5083, 5147, 1024, 44, 10, 1, false⟩,
   ⟨5147, 5211, 1024, 43, 9, 1, false⟩, ⟨5211, 5275, 1024, 43, 9, 1, false⟩,
   ⟨5275, 5339, 1024, 43, 9, 1, false⟩, ⟨5339, 5467, 1024, 43, 11, 1, false⟩,
   ⟨5467, 5595, 1024, 43, 10, 1, false⟩, ⟨5595, 5723, 1024, 43, 9, 1, false⟩,
   ⟨5723, 5851, 1024, 43, 9, 1, false⟩, ⟨5851, 5979, 1024, 43, 8, 1, false⟩,
   ⟨5979, 6107, 1024, 43, 8, 1, false⟩, ⟨6107, 6235, 1024, 43, 7, 1, false⟩,
   ⟨6235, 6363, 1024, 42, 7, 1, false⟩, ⟨6363, 6491, 1024, 42, 7, 1, false⟩,
   ⟨6491, 6747, 1024, 42, 10, 1, false⟩, ⟨6747, 7003, 1024, 42, 8, 1, false⟩]
def pcp097_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7003, 7259, 1024, 42, 8, 1, false⟩, ⟨7259, 7515, 1024, 41, 7, 1, false⟩,
   ⟨7515, 7771, 1024, 41, 7, 1, false⟩, ⟨7771, 8027, 1024, 41, 7, 1, false⟩,
   ⟨8027, 8283, 1024, 41, 7, 1, false⟩, ⟨8283, 8539, 1024, 40, 6, 1, false⟩,
   ⟨8539, 8795, 1024, 40, 6, 1, false⟩, ⟨8795, 9051, 1024, 40, 6, 1, false⟩,
   ⟨9051, 9307, 1024, 40, 5, 1, false⟩, ⟨9307, 9563, 1024, 39, 5, 1, false⟩,
   ⟨9563, 9819, 1024, 39, 5, 1, false⟩, ⟨9819, 10075, 1024, 39, 5, 1, false⟩,
   ⟨10075, 10587, 1024, 39, 8, 1, false⟩, ⟨10587, 11099, 1024, 38, 7, 1, false⟩,
   ⟨11099, 11611, 1024, 38, 6, 1, false⟩, ⟨11611, 12123, 1024, 37, 6, 1, false⟩,
   ⟨12123, 12635, 1024, 37, 6, 1, false⟩, ⟨12635, 13147, 1024, 36, 5, 1, false⟩,
   ⟨13147, 13659, 1024, 36, 5, 1, false⟩, ⟨13659, 14171, 1024, 35, 5, 1, false⟩,
   ⟨14171, 14683, 1024, 35, 5, 1, false⟩, ⟨14683, 15195, 1024, 34, 5, 1, false⟩,
   ⟨15195, 15707, 1024, 34, 5, 1, false⟩, ⟨15707, 16219, 1024, 33, 5, 1, false⟩,
   ⟨16219, 16731, 1024, 33, 6, 0, false⟩, ⟨16731, 17755, 1024, 32, 7, 1, false⟩,
   ⟨17755, 18779, 1024, 31, 6, 1, false⟩, ⟨18779, 19803, 1024, 30, 5, 1, false⟩,
   ⟨19803, 20827, 1024, 29, 6, 0, false⟩, ⟨20827, 21851, 1024, 28, 5, 0, false⟩,
   ⟨21851, 22875, 1024, 27, 5, 0, false⟩, ⟨22875, 23899, 1024, 26, 5, 0, false⟩,
   ⟨23899, 24923, 1024, 25, 4, 0, false⟩, ⟨24923, 25947, 1024, 24, 4, 0, false⟩,
   ⟨25947, 26971, 1024, 23, 4, 0, false⟩, ⟨26971, 27995, 1024, 22, 4, 0, false⟩,
   ⟨27995, 30043, 1024, 21, 6, 1, false⟩, ⟨30043, 32091, 1024, 19, 6, 0, false⟩,
   ⟨32091, 34139, 1024, 17, 5, 0, false⟩, ⟨34139, 36187, 1024, 15, 5, 0, false⟩,
   ⟨36187, 38235, 1024, 13, 5, 0, false⟩, ⟨38235, 40283, 1024, 11, 5, 0, false⟩,
   ⟨40283, 42331, 1024, 9, 4, 0, false⟩, ⟨42331, 44379, 1024, 7, 4, 0, false⟩,
   ⟨44379, 46427, 1024, 5, 4, 0, false⟩, ⟨46427, 49152, 1024, 3, 3, 0, false⟩]
def pcp097_od2_s1_boxes : List OddFastBox :=
  pcp097_od2_s1_boxes_c0 ++ pcp097_od2_s1_boxes_c1
private theorem pcp097_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 2 48 1 49152 1024
      7003 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 2 48 1 49152 1024
      3885 1024 (pcp097_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_59 <|
  hr
private theorem pcp097_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 2 48 1 49152 1024
      7003 1024 pcp097_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp097_od2_s1_105 <|
  checkOddSegFast_nil (by decide)
theorem pcp097_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp097_pPos pcp097_pNeg pcp097_pPosCol pcp097_pNegCol
      1024 1027 2440 2455 2000 2 48 1 49152 1024
      3885 1024 pcp097_od2_s1_boxes = true :=
  pcp097_od2_s1_ok_s0 <|
  pcp097_od2_s1_ok_last

theorem pcp097_od2_s1 :
    OnRect 1024 1027 2440 2455 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp097_alpha 48 1 2
        3885 1024 49152 1024) :=
  pcp097_oddSeg 2 3885 1024 (by decide) 49152 1024 (by decide)
    pcp097_od2_s1_boxes rfl pcp097_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
