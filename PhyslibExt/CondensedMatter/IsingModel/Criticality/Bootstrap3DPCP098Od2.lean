/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP098Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[123/100,99/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp098_od2_s0_0 :
    pcp098_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_1 :
    pcp098_odBoxOk 2
      ⟨49, 50, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_2 :
    pcp098_odBoxOk 2
      ⟨50, 51, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_3 :
    pcp098_odBoxOk 2
      ⟨102, 103, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_4 :
    pcp098_odBoxOk 2
      ⟨103, 104, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_5 :
    pcp098_odBoxOk 2
      ⟨104, 105, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_6 :
    pcp098_odBoxOk 2
      ⟨210, 211, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_7 :
    pcp098_odBoxOk 2
      ⟨422, 423, 128, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_8 :
    pcp098_odBoxOk 2
      ⟨846, 847, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp098_od2_s0_9 :
    pcp098_odBoxOk 2
      ⟨3388, 3389, 1024, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp098_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 12, 1, true⟩, ⟨50, 51, 16, 45, 13, 1, true⟩,
   ⟨102, 103, 32, 45, 12, 1, true⟩, ⟨103, 104, 32, 45, 13, 1, true⟩,
   ⟨104, 105, 32, 45, 14, 1, true⟩, ⟨210, 211, 64, 45, 15, 1, true⟩,
   ⟨422, 423, 128, 45, 13, 4, true⟩, ⟨846, 847, 256, 51, 15, 4, true⟩,
   ⟨3388, 3389, 1024, 51, 15, 4, true⟩]
theorem pcp098_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 2 48 1 3389 1024 48 16 pcp098_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp098_od2_s0 :
    OnRect 1024 1027 2460 2475 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp098_alpha 48 1 2
        48 16 3389 1024) :=
  pcp098_oddSeg 2 48 16 (by decide) 3389 1024 (by decide)
    pcp098_od2_s0_boxes rfl pcp098_od2_s0_ok

theorem pcp098_od2_s1_0 :
    pcp098_odBoxOk 2
      ⟨3885, 3887, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_1 :
    pcp098_odBoxOk 2
      ⟨3887, 3891, 1024, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_2 :
    pcp098_odBoxOk 2
      ⟨3891, 3899, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_3 :
    pcp098_odBoxOk 2
      ⟨3899, 3915, 1024, 45, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_4 :
    pcp098_odBoxOk 2
      ⟨3915, 3931, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_5 :
    pcp098_odBoxOk 2
      ⟨3931, 3947, 1024, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_6 :
    pcp098_odBoxOk 2
      ⟨3947, 3963, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_7 :
    pcp098_odBoxOk 2
      ⟨3963, 3979, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_8 :
    pcp098_odBoxOk 2
      ⟨3979, 3995, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_9 :
    pcp098_odBoxOk 2
      ⟨3995, 4011, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_10 :
    pcp098_odBoxOk 2
      ⟨4011, 4027, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_11 :
    pcp098_odBoxOk 2
      ⟨4027, 4043, 1024, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_12 :
    pcp098_odBoxOk 2
      ⟨4043, 4075, 1024, 45, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_13 :
    pcp098_odBoxOk 2
      ⟨4075, 4107, 1024, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_14 :
    pcp098_odBoxOk 2
      ⟨4107, 4139, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_15 :
    pcp098_odBoxOk 2
      ⟨4139, 4171, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_16 :
    pcp098_odBoxOk 2
      ⟨4171, 4203, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_17 :
    pcp098_odBoxOk 2
      ⟨4203, 4235, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_18 :
    pcp098_odBoxOk 2
      ⟨4235, 4251, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_19 :
    pcp098_odBoxOk 2
      ⟨4251, 4267, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_20 :
    pcp098_odBoxOk 2
      ⟨4267, 4283, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_21 :
    pcp098_odBoxOk 2
      ⟨4283, 4299, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_22 :
    pcp098_odBoxOk 2
      ⟨4299, 4315, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_23 :
    pcp098_odBoxOk 2
      ⟨4315, 4331, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_24 :
    pcp098_odBoxOk 2
      ⟨4331, 4347, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_25 :
    pcp098_odBoxOk 2
      ⟨4347, 4363, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_26 :
    pcp098_odBoxOk 2
      ⟨4363, 4379, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_27 :
    pcp098_odBoxOk 2
      ⟨4379, 4395, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_28 :
    pcp098_odBoxOk 2
      ⟨4395, 4411, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_29 :
    pcp098_odBoxOk 2
      ⟨4411, 4427, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_30 :
    pcp098_odBoxOk 2
      ⟨4427, 4443, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_31 :
    pcp098_odBoxOk 2
      ⟨4443, 4459, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_32 :
    pcp098_odBoxOk 2
      ⟨4459, 4475, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_33 :
    pcp098_odBoxOk 2
      ⟨4475, 4491, 1024, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_34 :
    pcp098_odBoxOk 2
      ⟨4491, 4507, 1024, 44, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_35 :
    pcp098_odBoxOk 2
      ⟨4507, 4523, 1024, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_36 :
    pcp098_odBoxOk 2
      ⟨4523, 4539, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_37 :
    pcp098_odBoxOk 2
      ⟨4539, 4555, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_38 :
    pcp098_odBoxOk 2
      ⟨4555, 4571, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_39 :
    pcp098_odBoxOk 2
      ⟨4571, 4587, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_40 :
    pcp098_odBoxOk 2
      ⟨4587, 4603, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_41 :
    pcp098_odBoxOk 2
      ⟨4603, 4619, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_42 :
    pcp098_odBoxOk 2
      ⟨4619, 4635, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_43 :
    pcp098_odBoxOk 2
      ⟨4635, 4667, 1024, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_44 :
    pcp098_odBoxOk 2
      ⟨4667, 4699, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_45 :
    pcp098_odBoxOk 2
      ⟨4699, 4731, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_46 :
    pcp098_odBoxOk 2
      ⟨4731, 4763, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_47 :
    pcp098_odBoxOk 2
      ⟨4763, 4795, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_48 :
    pcp098_odBoxOk 2
      ⟨4795, 4827, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_49 :
    pcp098_odBoxOk 2
      ⟨4827, 4859, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_50 :
    pcp098_odBoxOk 2
      ⟨4859, 4923, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_51 :
    pcp098_odBoxOk 2
      ⟨4923, 4987, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_52 :
    pcp098_odBoxOk 2
      ⟨4987, 5051, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_53 :
    pcp098_odBoxOk 2
      ⟨5051, 5115, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_54 :
    pcp098_odBoxOk 2
      ⟨5115, 5179, 1024, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_55 :
    pcp098_odBoxOk 2
      ⟨5179, 5243, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_56 :
    pcp098_odBoxOk 2
      ⟨5243, 5307, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_57 :
    pcp098_odBoxOk 2
      ⟨5307, 5371, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_58 :
    pcp098_odBoxOk 2
      ⟨5371, 5499, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_59 :
    pcp098_odBoxOk 2
      ⟨5499, 5627, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_60 :
    pcp098_odBoxOk 2
      ⟨5627, 5755, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_61 :
    pcp098_odBoxOk 2
      ⟨5755, 5883, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_62 :
    pcp098_odBoxOk 2
      ⟨5883, 6011, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_63 :
    pcp098_odBoxOk 2
      ⟨6011, 6139, 1024, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_64 :
    pcp098_odBoxOk 2
      ⟨6139, 6267, 1024, 43, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_65 :
    pcp098_odBoxOk 2
      ⟨6267, 6395, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_66 :
    pcp098_odBoxOk 2
      ⟨6395, 6523, 1024, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_67 :
    pcp098_odBoxOk 2
      ⟨6523, 6779, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_68 :
    pcp098_odBoxOk 2
      ⟨6779, 7035, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_69 :
    pcp098_odBoxOk 2
      ⟨7035, 7291, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_70 :
    pcp098_odBoxOk 2
      ⟨7291, 7547, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_71 :
    pcp098_odBoxOk 2
      ⟨7547, 7803, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_72 :
    pcp098_odBoxOk 2
      ⟨7803, 8059, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_73 :
    pcp098_odBoxOk 2
      ⟨8059, 8315, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_74 :
    pcp098_odBoxOk 2
      ⟨8315, 8571, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_75 :
    pcp098_odBoxOk 2
      ⟨8571, 8827, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_76 :
    pcp098_odBoxOk 2
      ⟨8827, 9083, 1024, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_77 :
    pcp098_odBoxOk 2
      ⟨9083, 9339, 1024, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_78 :
    pcp098_odBoxOk 2
      ⟨9339, 9595, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_79 :
    pcp098_odBoxOk 2
      ⟨9595, 9851, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_80 :
    pcp098_odBoxOk 2
      ⟨9851, 10107, 1024, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_81 :
    pcp098_odBoxOk 2
      ⟨10107, 10619, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_82 :
    pcp098_odBoxOk 2
      ⟨10619, 11131, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_83 :
    pcp098_odBoxOk 2
      ⟨11131, 11643, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_84 :
    pcp098_odBoxOk 2
      ⟨11643, 12155, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_85 :
    pcp098_odBoxOk 2
      ⟨12155, 12667, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_86 :
    pcp098_odBoxOk 2
      ⟨12667, 13179, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_87 :
    pcp098_odBoxOk 2
      ⟨13179, 13691, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_88 :
    pcp098_odBoxOk 2
      ⟨13691, 14203, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_89 :
    pcp098_odBoxOk 2
      ⟨14203, 14715, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_90 :
    pcp098_odBoxOk 2
      ⟨14715, 15227, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_91 :
    pcp098_odBoxOk 2
      ⟨15227, 15739, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_92 :
    pcp098_odBoxOk 2
      ⟨15739, 16251, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_93 :
    pcp098_odBoxOk 2
      ⟨16251, 16763, 1024, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_94 :
    pcp098_odBoxOk 2
      ⟨16763, 17787, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_95 :
    pcp098_odBoxOk 2
      ⟨17787, 18811, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_96 :
    pcp098_odBoxOk 2
      ⟨18811, 19835, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_97 :
    pcp098_odBoxOk 2
      ⟨19835, 20859, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_98 :
    pcp098_odBoxOk 2
      ⟨20859, 21883, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_99 :
    pcp098_odBoxOk 2
      ⟨21883, 22907, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_100 :
    pcp098_odBoxOk 2
      ⟨22907, 23931, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_101 :
    pcp098_odBoxOk 2
      ⟨23931, 24955, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_102 :
    pcp098_odBoxOk 2
      ⟨24955, 25979, 1024, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_103 :
    pcp098_odBoxOk 2
      ⟨25979, 27003, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_104 :
    pcp098_odBoxOk 2
      ⟨27003, 28027, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_105 :
    pcp098_odBoxOk 2
      ⟨28027, 30075, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_106 :
    pcp098_odBoxOk 2
      ⟨30075, 32123, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_107 :
    pcp098_odBoxOk 2
      ⟨32123, 34171, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_108 :
    pcp098_odBoxOk 2
      ⟨34171, 36219, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_109 :
    pcp098_odBoxOk 2
      ⟨36219, 38267, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_110 :
    pcp098_odBoxOk 2
      ⟨38267, 40315, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_111 :
    pcp098_odBoxOk 2
      ⟨40315, 42363, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_112 :
    pcp098_odBoxOk 2
      ⟨42363, 44411, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_113 :
    pcp098_odBoxOk 2
      ⟨44411, 46459, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp098_od2_s1_114 :
    pcp098_odBoxOk 2
      ⟨46459, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp098_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨3885, 3887, 1024, 51, 15, 1, false⟩, ⟨3887, 3891, 1024, 51, 15, 1, false⟩,
   ⟨3891, 3899, 1024, 45, 15, 1, false⟩, ⟨3899, 3915, 1024, 45, 15, 2, false⟩,
   ⟨3915, 3931, 1024, 45, 15, 1, false⟩, ⟨3931, 3947, 1024, 45, 14, 1, false⟩,
   ⟨3947, 3963, 1024, 45, 13, 1, false⟩, ⟨3963, 3979, 1024, 45, 13, 1, false⟩,
   ⟨3979, 3995, 1024, 45, 13, 1, false⟩, ⟨3995, 4011, 1024, 45, 13, 1, false⟩,
   ⟨4011, 4027, 1024, 45, 13, 1, false⟩, ⟨4027, 4043, 1024, 45, 13, 1, false⟩,
   ⟨4043, 4075, 1024, 45, 17, 1, false⟩, ⟨4075, 4107, 1024, 45, 15, 1, false⟩,
   ⟨4107, 4139, 1024, 44, 14, 1, false⟩, ⟨4139, 4171, 1024, 44, 14, 1, false⟩,
   ⟨4171, 4203, 1024, 44, 15, 1, false⟩, ⟨4203, 4235, 1024, 44, 15, 1, false⟩,
   ⟨4235, 4251, 1024, 44, 13, 1, false⟩, ⟨4251, 4267, 1024, 44, 13, 1, false⟩,
   ⟨4267, 4283, 1024, 44, 13, 1, false⟩, ⟨4283, 4299, 1024, 44, 13, 1, false⟩,
   ⟨4299, 4315, 1024, 44, 13, 1, false⟩, ⟨4315, 4331, 1024, 44, 13, 1, false⟩,
   ⟨4331, 4347, 1024, 44, 13, 1, false⟩, ⟨4347, 4363, 1024, 44, 13, 1, false⟩,
   ⟨4363, 4379, 1024, 44, 14, 1, false⟩, ⟨4379, 4395, 1024, 44, 14, 1, false⟩,
   ⟨4395, 4411, 1024, 44, 14, 1, false⟩, ⟨4411, 4427, 1024, 44, 15, 1, false⟩,
   ⟨4427, 4443, 1024, 44, 15, 1, false⟩, ⟨4443, 4459, 1024, 44, 15, 1, false⟩,
   ⟨4459, 4475, 1024, 44, 17, 1, false⟩, ⟨4475, 4491, 1024, 44, 15, 2, false⟩,
   ⟨4491, 4507, 1024, 44, 15, 2, false⟩, ⟨4507, 4523, 1024, 44, 17, 1, false⟩,
   ⟨4523, 4539, 1024, 44, 15, 1, false⟩, ⟨4539, 4555, 1024, 44, 15, 1, false⟩,
   ⟨4555, 4571, 1024, 44, 14, 1, false⟩, ⟨4571, 4587, 1024, 44, 14, 1, false⟩,
   ⟨4587, 4603, 1024, 44, 13, 1, false⟩, ⟨4603, 4619, 1024, 44, 13, 1, false⟩,
   ⟨4619, 4635, 1024, 44, 13, 1, false⟩, ⟨4635, 4667, 1024, 44, 15, 1, false⟩,
   ⟨4667, 4699, 1024, 44, 13, 1, false⟩, ⟨4699, 4731, 1024, 44, 13, 1, false⟩,
   ⟨4731, 4763, 1024, 44, 12, 1, false⟩, ⟨4763, 4795, 1024, 44, 11, 1, false⟩,
   ⟨4795, 4827, 1024, 44, 11, 1, false⟩, ⟨4827, 4859, 1024, 44, 11, 1, false⟩,
   ⟨4859, 4923, 1024, 44, 13, 1, false⟩, ⟨4923, 4987, 1024, 44, 11, 1, false⟩,
   ⟨4987, 5051, 1024, 44, 11, 1, false⟩, ⟨5051, 5115, 1024, 44, 10, 1, false⟩,
   ⟨5115, 5179, 1024, 44, 10, 1, false⟩, ⟨5179, 5243, 1024, 43, 9, 1, false⟩,
   ⟨5243, 5307, 1024, 43, 9, 1, false⟩, ⟨5307, 5371, 1024, 43, 9, 1, false⟩,
   ⟨5371, 5499, 1024, 43, 11, 1, false⟩, ⟨5499, 5627, 1024, 43, 10, 1, false⟩]
def pcp098_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨5627, 5755, 1024, 43, 9, 1, false⟩, ⟨5755, 5883, 1024, 43, 9, 1, false⟩,
   ⟨5883, 6011, 1024, 43, 8, 1, false⟩, ⟨6011, 6139, 1024, 43, 8, 1, false⟩,
   ⟨6139, 6267, 1024, 43, 7, 1, false⟩, ⟨6267, 6395, 1024, 42, 7, 1, false⟩,
   ⟨6395, 6523, 1024, 42, 7, 1, false⟩, ⟨6523, 6779, 1024, 42, 10, 1, false⟩,
   ⟨6779, 7035, 1024, 42, 8, 1, false⟩, ⟨7035, 7291, 1024, 42, 8, 1, false⟩,
   ⟨7291, 7547, 1024, 41, 7, 1, false⟩, ⟨7547, 7803, 1024, 41, 7, 1, false⟩,
   ⟨7803, 8059, 1024, 41, 7, 1, false⟩, ⟨8059, 8315, 1024, 41, 7, 1, false⟩,
   ⟨8315, 8571, 1024, 40, 6, 1, false⟩, ⟨8571, 8827, 1024, 40, 6, 1, false⟩,
   ⟨8827, 9083, 1024, 40, 6, 1, false⟩, ⟨9083, 9339, 1024, 40, 5, 1, false⟩,
   ⟨9339, 9595, 1024, 39, 5, 1, false⟩, ⟨9595, 9851, 1024, 39, 5, 1, false⟩,
   ⟨9851, 10107, 1024, 39, 5, 1, false⟩, ⟨10107, 10619, 1024, 39, 8, 1, false⟩,
   ⟨10619, 11131, 1024, 38, 7, 1, false⟩, ⟨11131, 11643, 1024, 38, 6, 1, false⟩,
   ⟨11643, 12155, 1024, 37, 6, 1, false⟩, ⟨12155, 12667, 1024, 37, 6, 1, false⟩,
   ⟨12667, 13179, 1024, 36, 5, 1, false⟩, ⟨13179, 13691, 1024, 36, 5, 1, false⟩,
   ⟨13691, 14203, 1024, 35, 5, 1, false⟩, ⟨14203, 14715, 1024, 35, 5, 1, false⟩,
   ⟨14715, 15227, 1024, 34, 5, 1, false⟩, ⟨15227, 15739, 1024, 34, 5, 1, false⟩,
   ⟨15739, 16251, 1024, 33, 5, 1, false⟩, ⟨16251, 16763, 1024, 33, 6, 0, false⟩,
   ⟨16763, 17787, 1024, 32, 7, 1, false⟩, ⟨17787, 18811, 1024, 31, 6, 1, false⟩,
   ⟨18811, 19835, 1024, 30, 5, 1, false⟩, ⟨19835, 20859, 1024, 29, 6, 0, false⟩,
   ⟨20859, 21883, 1024, 28, 5, 0, false⟩, ⟨21883, 22907, 1024, 27, 5, 0, false⟩,
   ⟨22907, 23931, 1024, 26, 5, 0, false⟩, ⟨23931, 24955, 1024, 25, 5, 0, false⟩,
   ⟨24955, 25979, 1024, 24, 4, 0, false⟩, ⟨25979, 27003, 1024, 23, 4, 0, false⟩,
   ⟨27003, 28027, 1024, 22, 4, 0, false⟩, ⟨28027, 30075, 1024, 21, 6, 1, false⟩,
   ⟨30075, 32123, 1024, 19, 6, 0, false⟩, ⟨32123, 34171, 1024, 17, 5, 0, false⟩,
   ⟨34171, 36219, 1024, 15, 5, 0, false⟩, ⟨36219, 38267, 1024, 13, 5, 0, false⟩,
   ⟨38267, 40315, 1024, 11, 5, 0, false⟩, ⟨40315, 42363, 1024, 9, 4, 0, false⟩,
   ⟨42363, 44411, 1024, 7, 4, 0, false⟩, ⟨44411, 46459, 1024, 5, 4, 0, false⟩,
   ⟨46459, 49152, 1024, 3, 3, 0, false⟩]
def pcp098_od2_s1_boxes : List OddFastBox :=
  pcp098_od2_s1_boxes_c0 ++ pcp098_od2_s1_boxes_c1
private theorem pcp098_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 2 48 1 49152 1024
      5627 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 2 48 1 49152 1024
      3885 1024 (pcp098_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_59 <|
  hr
private theorem pcp098_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 2 48 1 49152 1024
      5627 1024 pcp098_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp098_od2_s1_114 <|
  checkOddSegFast_nil (by decide)
theorem pcp098_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp098_pPos pcp098_pNeg pcp098_pPosCol pcp098_pNegCol
      1024 1027 2460 2475 2000 2 48 1 49152 1024
      3885 1024 pcp098_od2_s1_boxes = true :=
  pcp098_od2_s1_ok_s0 <|
  pcp098_od2_s1_ok_last

theorem pcp098_od2_s1 :
    OnRect 1024 1027 2460 2475 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp098_alpha 48 1 2
        3885 1024 49152 1024) :=
  pcp098_oddSeg 2 3885 1024 (by decide) 49152 1024 (by decide)
    pcp098_od2_s1_boxes rfl pcp098_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
