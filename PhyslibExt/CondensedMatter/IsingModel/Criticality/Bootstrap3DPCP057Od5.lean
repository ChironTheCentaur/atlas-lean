/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP057Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[31/25,5/4]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp057_od5_s0_0 :
    pcp057_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_1 :
    pcp057_odBoxOk 5
      ⟨97, 98, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_2 :
    pcp057_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_3 :
    pcp057_odBoxOk 5
      ⟨99, 100, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_4 :
    pcp057_odBoxOk 5
      ⟨200, 201, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_5 :
    pcp057_odBoxOk 5
      ⟨201, 202, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_6 :
    pcp057_odBoxOk 5
      ⟨404, 405, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_7 :
    pcp057_odBoxOk 5
      ⟨810, 811, 128, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp057_od5_s0_8 :
    pcp057_odBoxOk 5
      ⟨3244, 3245, 512, 48, 15, 4, true⟩ = true := by
  decide +kernel
def pcp057_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 10, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 12, 1, true⟩, ⟨200, 201, 32, 42, 11, 1, true⟩,
   ⟨201, 202, 32, 42, 13, 1, true⟩, ⟨404, 405, 64, 42, 13, 1, true⟩,
   ⟨810, 811, 128, 42, 13, 4, true⟩, ⟨3244, 3245, 512, 48, 15, 4, true⟩]
theorem pcp057_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 5 48 1 3245 512 96 16 pcp057_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s0_8 <|
  checkOddSegFast_nil (by decide)

theorem pcp057_od5_s0 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 5
        96 16 3245 512) :=
  pcp057_oddSeg 5 96 16 (by decide) 3245 512 (by decide)
    pcp057_od5_s0_boxes rfl pcp057_od5_s0_ok

theorem pcp057_od5_s1_0 :
    pcp057_odBoxOk 5
      ⟨3373, 3375, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_1 :
    pcp057_odBoxOk 5
      ⟨3375, 3379, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_2 :
    pcp057_odBoxOk 5
      ⟨3379, 3387, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_3 :
    pcp057_odBoxOk 5
      ⟨3387, 3403, 512, 42, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_4 :
    pcp057_odBoxOk 5
      ⟨3403, 3419, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_5 :
    pcp057_odBoxOk 5
      ⟨3419, 3435, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_6 :
    pcp057_odBoxOk 5
      ⟨3435, 3451, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_7 :
    pcp057_odBoxOk 5
      ⟨3451, 3467, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_8 :
    pcp057_odBoxOk 5
      ⟨3467, 3483, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_9 :
    pcp057_odBoxOk 5
      ⟨3483, 3515, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_10 :
    pcp057_odBoxOk 5
      ⟨3515, 3547, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_11 :
    pcp057_odBoxOk 5
      ⟨3547, 3579, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_12 :
    pcp057_odBoxOk 5
      ⟨3579, 3611, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_13 :
    pcp057_odBoxOk 5
      ⟨3611, 3643, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_14 :
    pcp057_odBoxOk 5
      ⟨3643, 3675, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_15 :
    pcp057_odBoxOk 5
      ⟨3675, 3707, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_16 :
    pcp057_odBoxOk 5
      ⟨3707, 3739, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_17 :
    pcp057_odBoxOk 5
      ⟨3739, 3771, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_18 :
    pcp057_odBoxOk 5
      ⟨3771, 3803, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_19 :
    pcp057_odBoxOk 5
      ⟨3803, 3835, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_20 :
    pcp057_odBoxOk 5
      ⟨3835, 3867, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_21 :
    pcp057_odBoxOk 5
      ⟨3867, 3899, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_22 :
    pcp057_odBoxOk 5
      ⟨3899, 3931, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_23 :
    pcp057_odBoxOk 5
      ⟨3931, 3963, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_24 :
    pcp057_odBoxOk 5
      ⟨3963, 3995, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_25 :
    pcp057_odBoxOk 5
      ⟨3995, 4027, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_26 :
    pcp057_odBoxOk 5
      ⟨4027, 4059, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_27 :
    pcp057_odBoxOk 5
      ⟨4059, 4091, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_28 :
    pcp057_odBoxOk 5
      ⟨4091, 4123, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_29 :
    pcp057_odBoxOk 5
      ⟨4123, 4155, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_30 :
    pcp057_odBoxOk 5
      ⟨4155, 4187, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_31 :
    pcp057_odBoxOk 5
      ⟨4187, 4219, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_32 :
    pcp057_odBoxOk 5
      ⟨4219, 4251, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_33 :
    pcp057_odBoxOk 5
      ⟨4251, 4283, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_34 :
    pcp057_odBoxOk 5
      ⟨4283, 4315, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_35 :
    pcp057_odBoxOk 5
      ⟨4315, 4347, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_36 :
    pcp057_odBoxOk 5
      ⟨4347, 4379, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_37 :
    pcp057_odBoxOk 5
      ⟨4379, 4411, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_38 :
    pcp057_odBoxOk 5
      ⟨4411, 4443, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_39 :
    pcp057_odBoxOk 5
      ⟨4443, 4475, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_40 :
    pcp057_odBoxOk 5
      ⟨4475, 4507, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_41 :
    pcp057_odBoxOk 5
      ⟨4507, 4539, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_42 :
    pcp057_odBoxOk 5
      ⟨4539, 4571, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_43 :
    pcp057_odBoxOk 5
      ⟨4571, 4603, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_44 :
    pcp057_odBoxOk 5
      ⟨4603, 4635, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_45 :
    pcp057_odBoxOk 5
      ⟨4635, 4667, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_46 :
    pcp057_odBoxOk 5
      ⟨4667, 4699, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_47 :
    pcp057_odBoxOk 5
      ⟨4699, 4731, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_48 :
    pcp057_odBoxOk 5
      ⟨4731, 4763, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_49 :
    pcp057_odBoxOk 5
      ⟨4763, 4795, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_50 :
    pcp057_odBoxOk 5
      ⟨4795, 4859, 512, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_51 :
    pcp057_odBoxOk 5
      ⟨4859, 4923, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_52 :
    pcp057_odBoxOk 5
      ⟨4923, 4987, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_53 :
    pcp057_odBoxOk 5
      ⟨4987, 5051, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_54 :
    pcp057_odBoxOk 5
      ⟨5051, 5115, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_55 :
    pcp057_odBoxOk 5
      ⟨5115, 5179, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_56 :
    pcp057_odBoxOk 5
      ⟨5179, 5243, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_57 :
    pcp057_odBoxOk 5
      ⟨5243, 5307, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_58 :
    pcp057_odBoxOk 5
      ⟨5307, 5371, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_59 :
    pcp057_odBoxOk 5
      ⟨5371, 5435, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_60 :
    pcp057_odBoxOk 5
      ⟨5435, 5499, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_61 :
    pcp057_odBoxOk 5
      ⟨5499, 5563, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_62 :
    pcp057_odBoxOk 5
      ⟨5563, 5627, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_63 :
    pcp057_odBoxOk 5
      ⟨5627, 5691, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_64 :
    pcp057_odBoxOk 5
      ⟨5691, 5819, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_65 :
    pcp057_odBoxOk 5
      ⟨5819, 5947, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_66 :
    pcp057_odBoxOk 5
      ⟨5947, 6075, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_67 :
    pcp057_odBoxOk 5
      ⟨6075, 6203, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_68 :
    pcp057_odBoxOk 5
      ⟨6203, 6331, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_69 :
    pcp057_odBoxOk 5
      ⟨6331, 6459, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_70 :
    pcp057_odBoxOk 5
      ⟨6459, 6587, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_71 :
    pcp057_odBoxOk 5
      ⟨6587, 6715, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_72 :
    pcp057_odBoxOk 5
      ⟨6715, 6843, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_73 :
    pcp057_odBoxOk 5
      ⟨6843, 6971, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_74 :
    pcp057_odBoxOk 5
      ⟨6971, 7099, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_75 :
    pcp057_odBoxOk 5
      ⟨7099, 7227, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_76 :
    pcp057_odBoxOk 5
      ⟨7227, 7355, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_77 :
    pcp057_odBoxOk 5
      ⟨7355, 7611, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_78 :
    pcp057_odBoxOk 5
      ⟨7611, 7867, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_79 :
    pcp057_odBoxOk 5
      ⟨7867, 8123, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_80 :
    pcp057_odBoxOk 5
      ⟨8123, 8379, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_81 :
    pcp057_odBoxOk 5
      ⟨8379, 8635, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_82 :
    pcp057_odBoxOk 5
      ⟨8635, 8891, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_83 :
    pcp057_odBoxOk 5
      ⟨8891, 9147, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_84 :
    pcp057_odBoxOk 5
      ⟨9147, 9403, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_85 :
    pcp057_odBoxOk 5
      ⟨9403, 9659, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_86 :
    pcp057_odBoxOk 5
      ⟨9659, 9915, 512, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_87 :
    pcp057_odBoxOk 5
      ⟨9915, 10171, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_88 :
    pcp057_odBoxOk 5
      ⟨10171, 10427, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_89 :
    pcp057_odBoxOk 5
      ⟨10427, 10683, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_90 :
    pcp057_odBoxOk 5
      ⟨10683, 11195, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_91 :
    pcp057_odBoxOk 5
      ⟨11195, 11707, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_92 :
    pcp057_odBoxOk 5
      ⟨11707, 12219, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_93 :
    pcp057_odBoxOk 5
      ⟨12219, 12731, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_94 :
    pcp057_odBoxOk 5
      ⟨12731, 13243, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_95 :
    pcp057_odBoxOk 5
      ⟨13243, 13755, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_96 :
    pcp057_odBoxOk 5
      ⟨13755, 14267, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_97 :
    pcp057_odBoxOk 5
      ⟨14267, 14779, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_98 :
    pcp057_odBoxOk 5
      ⟨14779, 15291, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_99 :
    pcp057_odBoxOk 5
      ⟨15291, 15803, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_100 :
    pcp057_odBoxOk 5
      ⟨15803, 16315, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_101 :
    pcp057_odBoxOk 5
      ⟨16315, 16827, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_102 :
    pcp057_odBoxOk 5
      ⟨16827, 17339, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_103 :
    pcp057_odBoxOk 5
      ⟨17339, 17851, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_104 :
    pcp057_odBoxOk 5
      ⟨17851, 18875, 512, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_105 :
    pcp057_odBoxOk 5
      ⟨18875, 19899, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_106 :
    pcp057_odBoxOk 5
      ⟨19899, 20923, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_107 :
    pcp057_odBoxOk 5
      ⟨20923, 21947, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_108 :
    pcp057_odBoxOk 5
      ⟨21947, 22971, 512, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_109 :
    pcp057_odBoxOk 5
      ⟨45942, 47547, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp057_od5_s1_110 :
    pcp057_odBoxOk 5
      ⟨47547, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp057_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨3373, 3375, 512, 48, 12, 1, false⟩, ⟨3375, 3379, 512, 42, 12, 1, false⟩,
   ⟨3379, 3387, 512, 42, 12, 1, false⟩, ⟨3387, 3403, 512, 42, 14, 2, false⟩,
   ⟨3403, 3419, 512, 42, 12, 1, false⟩, ⟨3419, 3435, 512, 42, 11, 1, false⟩,
   ⟨3435, 3451, 512, 42, 10, 1, false⟩, ⟨3451, 3467, 512, 42, 10, 1, false⟩,
   ⟨3467, 3483, 512, 42, 10, 1, false⟩, ⟨3483, 3515, 512, 42, 12, 1, false⟩,
   ⟨3515, 3547, 512, 42, 11, 1, false⟩, ⟨3547, 3579, 512, 42, 10, 1, false⟩,
   ⟨3579, 3611, 512, 42, 10, 1, false⟩, ⟨3611, 3643, 512, 41, 9, 1, false⟩,
   ⟨3643, 3675, 512, 41, 9, 1, false⟩, ⟨3675, 3707, 512, 41, 9, 1, false⟩,
   ⟨3707, 3739, 512, 41, 9, 1, false⟩, ⟨3739, 3771, 512, 41, 9, 1, false⟩,
   ⟨3771, 3803, 512, 41, 9, 1, false⟩, ⟨3803, 3835, 512, 41, 9, 1, false⟩,
   ⟨3835, 3867, 512, 41, 9, 1, false⟩, ⟨3867, 3899, 512, 41, 8, 1, false⟩,
   ⟨3899, 3931, 512, 41, 8, 1, false⟩, ⟨3931, 3963, 512, 41, 8, 1, false⟩,
   ⟨3963, 3995, 512, 41, 8, 1, false⟩, ⟨3995, 4027, 512, 41, 8, 1, false⟩,
   ⟨4027, 4059, 512, 41, 8, 1, false⟩, ⟨4059, 4091, 512, 41, 8, 1, false⟩,
   ⟨4091, 4123, 512, 41, 8, 1, false⟩, ⟨4123, 4155, 512, 40, 8, 1, false⟩,
   ⟨4155, 4187, 512, 40, 8, 1, false⟩, ⟨4187, 4219, 512, 40, 8, 1, false⟩,
   ⟨4219, 4251, 512, 40, 8, 1, false⟩, ⟨4251, 4283, 512, 40, 8, 1, false⟩,
   ⟨4283, 4315, 512, 40, 8, 1, false⟩, ⟨4315, 4347, 512, 40, 8, 1, false⟩,
   ⟨4347, 4379, 512, 40, 8, 1, false⟩, ⟨4379, 4411, 512, 40, 8, 1, false⟩,
   ⟨4411, 4443, 512, 40, 8, 1, false⟩, ⟨4443, 4475, 512, 40, 8, 1, false⟩,
   ⟨4475, 4507, 512, 40, 8, 1, false⟩, ⟨4507, 4539, 512, 40, 8, 1, false⟩,
   ⟨4539, 4571, 512, 40, 8, 1, false⟩, ⟨4571, 4603, 512, 40, 8, 1, false⟩,
   ⟨4603, 4635, 512, 40, 8, 1, false⟩, ⟨4635, 4667, 512, 39, 7, 1, false⟩,
   ⟨4667, 4699, 512, 39, 7, 1, false⟩, ⟨4699, 4731, 512, 39, 7, 1, false⟩,
   ⟨4731, 4763, 512, 39, 7, 1, false⟩, ⟨4763, 4795, 512, 39, 7, 1, false⟩,
   ⟨4795, 4859, 512, 39, 10, 1, false⟩, ⟨4859, 4923, 512, 39, 9, 1, false⟩,
   ⟨4923, 4987, 512, 39, 8, 1, false⟩, ⟨4987, 5051, 512, 39, 8, 1, false⟩,
   ⟨5051, 5115, 512, 39, 7, 1, false⟩, ⟨5115, 5179, 512, 39, 7, 1, false⟩,
   ⟨5179, 5243, 512, 38, 7, 1, false⟩, ⟨5243, 5307, 512, 38, 7, 1, false⟩,
   ⟨5307, 5371, 512, 38, 7, 1, false⟩, ⟨5371, 5435, 512, 38, 6, 1, false⟩]
def pcp057_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨5435, 5499, 512, 38, 6, 1, false⟩, ⟨5499, 5563, 512, 38, 6, 1, false⟩,
   ⟨5563, 5627, 512, 38, 6, 1, false⟩, ⟨5627, 5691, 512, 38, 6, 1, false⟩,
   ⟨5691, 5819, 512, 37, 8, 1, false⟩, ⟨5819, 5947, 512, 37, 7, 1, false⟩,
   ⟨5947, 6075, 512, 37, 7, 1, false⟩, ⟨6075, 6203, 512, 37, 6, 1, false⟩,
   ⟨6203, 6331, 512, 36, 6, 1, false⟩, ⟨6331, 6459, 512, 36, 6, 1, false⟩,
   ⟨6459, 6587, 512, 36, 5, 1, false⟩, ⟨6587, 6715, 512, 36, 5, 1, false⟩,
   ⟨6715, 6843, 512, 35, 5, 1, false⟩, ⟨6843, 6971, 512, 35, 5, 1, false⟩,
   ⟨6971, 7099, 512, 35, 5, 1, false⟩, ⟨7099, 7227, 512, 35, 5, 1, false⟩,
   ⟨7227, 7355, 512, 34, 5, 1, false⟩, ⟨7355, 7611, 512, 34, 7, 1, false⟩,
   ⟨7611, 7867, 512, 34, 6, 1, false⟩, ⟨7867, 8123, 512, 33, 6, 1, false⟩,
   ⟨8123, 8379, 512, 33, 5, 1, false⟩, ⟨8379, 8635, 512, 32, 5, 1, false⟩,
   ⟨8635, 8891, 512, 32, 5, 1, false⟩, ⟨8891, 9147, 512, 31, 5, 1, false⟩,
   ⟨9147, 9403, 512, 31, 5, 1, false⟩, ⟨9403, 9659, 512, 30, 5, 1, false⟩,
   ⟨9659, 9915, 512, 30, 4, 1, false⟩, ⟨9915, 10171, 512, 29, 6, 0, false⟩,
   ⟨10171, 10427, 512, 29, 5, 0, false⟩, ⟨10427, 10683, 512, 28, 5, 0, false⟩,
   ⟨10683, 11195, 512, 28, 7, 1, false⟩, ⟨11195, 11707, 512, 27, 6, 1, false⟩,
   ⟨11707, 12219, 512, 26, 5, 1, false⟩, ⟨12219, 12731, 512, 25, 6, 0, false⟩,
   ⟨12731, 13243, 512, 24, 5, 0, false⟩, ⟨13243, 13755, 512, 23, 5, 0, false⟩,
   ⟨13755, 14267, 512, 22, 5, 0, false⟩, ⟨14267, 14779, 512, 21, 5, 0, false⟩,
   ⟨14779, 15291, 512, 20, 4, 0, false⟩, ⟨15291, 15803, 512, 19, 4, 0, false⟩,
   ⟨15803, 16315, 512, 18, 4, 0, false⟩, ⟨16315, 16827, 512, 17, 4, 0, false⟩,
   ⟨16827, 17339, 512, 16, 4, 0, false⟩, ⟨17339, 17851, 512, 15, 4, 0, false⟩,
   ⟨17851, 18875, 512, 14, 6, 1, false⟩, ⟨18875, 19899, 512, 12, 6, 0, false⟩,
   ⟨19899, 20923, 512, 10, 5, 0, false⟩, ⟨20923, 21947, 512, 8, 5, 0, false⟩,
   ⟨21947, 22971, 512, 6, 5, 0, false⟩, ⟨45942, 47547, 1024, 4, 3, 0, false⟩,
   ⟨47547, 49152, 1024, 2, 2, 0, false⟩]
def pcp057_od5_s1_boxes : List OddFastBox :=
  pcp057_od5_s1_boxes_c0 ++ pcp057_od5_s1_boxes_c1
private theorem pcp057_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 5 48 1 49152 1024
      5435 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 5 48 1 49152 1024
      3373 512 (pcp057_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_59 <|
  hr
private theorem pcp057_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 5 48 1 49152 1024
      5435 512 pcp057_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp057_od5_s1_110 <|
  checkOddSegFast_nil (by decide)
theorem pcp057_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp057_pPos pcp057_pNeg pcp057_pPosCol pcp057_pNegCol
      515 517 1240 1250 1000 5 48 1 49152 1024
      3373 512 pcp057_od5_s1_boxes = true :=
  pcp057_od5_s1_ok_s0 <|
  pcp057_od5_s1_ok_last

theorem pcp057_od5_s1 :
    OnRect 515 517 1240 1250 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp057_alpha 48 1 5
        3373 512 49152 1024) :=
  pcp057_oddSeg 5 3373 512 (by decide) 49152 1024 (by decide)
    pcp057_od5_s1_boxes rfl pcp057_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
