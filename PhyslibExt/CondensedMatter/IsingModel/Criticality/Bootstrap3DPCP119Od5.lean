/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP119Core

/-!
# Parent Odd Continuum Chunk 5 for `[64/125,1027/2000]x[6/5,121/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp119_od5_s0_0 :
    pcp119_odBoxOk 5
      ⟨48, 49, 8, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_1 :
    pcp119_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_2 :
    pcp119_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_3 :
    pcp119_odBoxOk 5
      ⟨100, 101, 16, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_4 :
    pcp119_odBoxOk 5
      ⟨202, 203, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_5 :
    pcp119_odBoxOk 5
      ⟨203, 204, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_6 :
    pcp119_odBoxOk 5
      ⟨408, 409, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_7 :
    pcp119_odBoxOk 5
      ⟨818, 819, 128, 42, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_8 :
    pcp119_odBoxOk 5
      ⟨819, 820, 128, 42, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od5_s0_9 :
    pcp119_odBoxOk 5
      ⟨3280, 3281, 512, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp119_od5_s0_boxes : List OddFastBox :=
  [⟨48, 49, 8, 42, 12, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩, ⟨99, 100, 16, 42, 11, 1, true⟩,
   ⟨100, 101, 16, 42, 14, 4, true⟩, ⟨202, 203, 32, 42, 12, 1, true⟩,
   ⟨203, 204, 32, 42, 13, 1, true⟩, ⟨408, 409, 64, 42, 13, 1, true⟩,
   ⟨818, 819, 128, 42, 14, 1, true⟩, ⟨819, 820, 128, 42, 14, 4, true⟩,
   ⟨3280, 3281, 512, 48, 16, 5, true⟩]
theorem pcp119_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 5 48 1 3281 512 48 8 pcp119_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp119_od5_s0 :
    OnRect 1024 1027 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp119_alpha 48 1 5
        48 8 3281 512) :=
  pcp119_oddSeg 5 48 8 (by decide) 3281 512 (by decide)
    pcp119_od5_s0_boxes rfl pcp119_od5_s0_ok

theorem pcp119_od5_s1_0 :
    pcp119_odBoxOk 5
      ⟨3377, 3379, 512, 48, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_1 :
    pcp119_odBoxOk 5
      ⟨3379, 3383, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_2 :
    pcp119_odBoxOk 5
      ⟨3383, 3391, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_3 :
    pcp119_odBoxOk 5
      ⟨3391, 3399, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_4 :
    pcp119_odBoxOk 5
      ⟨3399, 3415, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_5 :
    pcp119_odBoxOk 5
      ⟨3415, 3431, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_6 :
    pcp119_odBoxOk 5
      ⟨3431, 3447, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_7 :
    pcp119_odBoxOk 5
      ⟨3447, 3463, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_8 :
    pcp119_odBoxOk 5
      ⟨3463, 3479, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_9 :
    pcp119_odBoxOk 5
      ⟨3479, 3495, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_10 :
    pcp119_odBoxOk 5
      ⟨3495, 3511, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_11 :
    pcp119_odBoxOk 5
      ⟨3511, 3527, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_12 :
    pcp119_odBoxOk 5
      ⟨3527, 3559, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_13 :
    pcp119_odBoxOk 5
      ⟨3559, 3591, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_14 :
    pcp119_odBoxOk 5
      ⟨3591, 3623, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_15 :
    pcp119_odBoxOk 5
      ⟨3623, 3655, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_16 :
    pcp119_odBoxOk 5
      ⟨3655, 3687, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_17 :
    pcp119_odBoxOk 5
      ⟨3687, 3719, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_18 :
    pcp119_odBoxOk 5
      ⟨3719, 3751, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_19 :
    pcp119_odBoxOk 5
      ⟨3751, 3783, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_20 :
    pcp119_odBoxOk 5
      ⟨3783, 3815, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_21 :
    pcp119_odBoxOk 5
      ⟨3815, 3847, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_22 :
    pcp119_odBoxOk 5
      ⟨3847, 3879, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_23 :
    pcp119_odBoxOk 5
      ⟨3879, 3911, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_24 :
    pcp119_odBoxOk 5
      ⟨3911, 3943, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_25 :
    pcp119_odBoxOk 5
      ⟨3943, 3975, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_26 :
    pcp119_odBoxOk 5
      ⟨3975, 4007, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_27 :
    pcp119_odBoxOk 5
      ⟨4007, 4039, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_28 :
    pcp119_odBoxOk 5
      ⟨4039, 4071, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_29 :
    pcp119_odBoxOk 5
      ⟨4071, 4103, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_30 :
    pcp119_odBoxOk 5
      ⟨4103, 4119, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_31 :
    pcp119_odBoxOk 5
      ⟨4119, 4135, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_32 :
    pcp119_odBoxOk 5
      ⟨4135, 4151, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_33 :
    pcp119_odBoxOk 5
      ⟨4151, 4167, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_34 :
    pcp119_odBoxOk 5
      ⟨4167, 4183, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_35 :
    pcp119_odBoxOk 5
      ⟨4183, 4199, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_36 :
    pcp119_odBoxOk 5
      ⟨4199, 4215, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_37 :
    pcp119_odBoxOk 5
      ⟨4215, 4231, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_38 :
    pcp119_odBoxOk 5
      ⟨4231, 4247, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_39 :
    pcp119_odBoxOk 5
      ⟨4247, 4279, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_40 :
    pcp119_odBoxOk 5
      ⟨4279, 4311, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_41 :
    pcp119_odBoxOk 5
      ⟨4311, 4343, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_42 :
    pcp119_odBoxOk 5
      ⟨4343, 4375, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_43 :
    pcp119_odBoxOk 5
      ⟨4375, 4407, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_44 :
    pcp119_odBoxOk 5
      ⟨4407, 4439, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_45 :
    pcp119_odBoxOk 5
      ⟨4439, 4471, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_46 :
    pcp119_odBoxOk 5
      ⟨4471, 4503, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_47 :
    pcp119_odBoxOk 5
      ⟨4503, 4535, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_48 :
    pcp119_odBoxOk 5
      ⟨4535, 4567, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_49 :
    pcp119_odBoxOk 5
      ⟨4567, 4599, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_50 :
    pcp119_odBoxOk 5
      ⟨4599, 4631, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_51 :
    pcp119_odBoxOk 5
      ⟨4631, 4663, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_52 :
    pcp119_odBoxOk 5
      ⟨4663, 4695, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_53 :
    pcp119_odBoxOk 5
      ⟨4695, 4759, 512, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_54 :
    pcp119_odBoxOk 5
      ⟨4759, 4823, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_55 :
    pcp119_odBoxOk 5
      ⟨4823, 4887, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_56 :
    pcp119_odBoxOk 5
      ⟨4887, 4951, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_57 :
    pcp119_odBoxOk 5
      ⟨4951, 5015, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_58 :
    pcp119_odBoxOk 5
      ⟨5015, 5079, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_59 :
    pcp119_odBoxOk 5
      ⟨5079, 5143, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_60 :
    pcp119_odBoxOk 5
      ⟨5143, 5207, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_61 :
    pcp119_odBoxOk 5
      ⟨5207, 5271, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_62 :
    pcp119_odBoxOk 5
      ⟨5271, 5335, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_63 :
    pcp119_odBoxOk 5
      ⟨5335, 5399, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_64 :
    pcp119_odBoxOk 5
      ⟨5399, 5463, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_65 :
    pcp119_odBoxOk 5
      ⟨5463, 5591, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_66 :
    pcp119_odBoxOk 5
      ⟨5591, 5719, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_67 :
    pcp119_odBoxOk 5
      ⟨5719, 5847, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_68 :
    pcp119_odBoxOk 5
      ⟨5847, 5975, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_69 :
    pcp119_odBoxOk 5
      ⟨5975, 6103, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_70 :
    pcp119_odBoxOk 5
      ⟨6103, 6231, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_71 :
    pcp119_odBoxOk 5
      ⟨6231, 6359, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_72 :
    pcp119_odBoxOk 5
      ⟨6359, 6487, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_73 :
    pcp119_odBoxOk 5
      ⟨6487, 6615, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_74 :
    pcp119_odBoxOk 5
      ⟨6615, 6743, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_75 :
    pcp119_odBoxOk 5
      ⟨6743, 6871, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_76 :
    pcp119_odBoxOk 5
      ⟨6871, 6999, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_77 :
    pcp119_odBoxOk 5
      ⟨6999, 7255, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_78 :
    pcp119_odBoxOk 5
      ⟨7255, 7511, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_79 :
    pcp119_odBoxOk 5
      ⟨7511, 7767, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_80 :
    pcp119_odBoxOk 5
      ⟨7767, 8023, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_81 :
    pcp119_odBoxOk 5
      ⟨8023, 8279, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_82 :
    pcp119_odBoxOk 5
      ⟨8279, 8535, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_83 :
    pcp119_odBoxOk 5
      ⟨8535, 8791, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_84 :
    pcp119_odBoxOk 5
      ⟨8791, 9047, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_85 :
    pcp119_odBoxOk 5
      ⟨9047, 9303, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_86 :
    pcp119_odBoxOk 5
      ⟨9303, 9559, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_87 :
    pcp119_odBoxOk 5
      ⟨9559, 9815, 512, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_88 :
    pcp119_odBoxOk 5
      ⟨9815, 10071, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_89 :
    pcp119_odBoxOk 5
      ⟨10071, 10583, 512, 29, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_90 :
    pcp119_odBoxOk 5
      ⟨10583, 11095, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_91 :
    pcp119_odBoxOk 5
      ⟨11095, 11607, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_92 :
    pcp119_odBoxOk 5
      ⟨11607, 12119, 512, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_93 :
    pcp119_odBoxOk 5
      ⟨12119, 12631, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_94 :
    pcp119_odBoxOk 5
      ⟨12631, 13143, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_95 :
    pcp119_odBoxOk 5
      ⟨13143, 13655, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_96 :
    pcp119_odBoxOk 5
      ⟨13655, 14167, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_97 :
    pcp119_odBoxOk 5
      ⟨14167, 14679, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_98 :
    pcp119_odBoxOk 5
      ⟨14679, 15191, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_99 :
    pcp119_odBoxOk 5
      ⟨15191, 15703, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_100 :
    pcp119_odBoxOk 5
      ⟨15703, 16215, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_101 :
    pcp119_odBoxOk 5
      ⟨16215, 16727, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_102 :
    pcp119_odBoxOk 5
      ⟨16727, 17751, 512, 16, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_103 :
    pcp119_odBoxOk 5
      ⟨17751, 18775, 512, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_104 :
    pcp119_odBoxOk 5
      ⟨18775, 19799, 512, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_105 :
    pcp119_odBoxOk 5
      ⟨19799, 20823, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_106 :
    pcp119_odBoxOk 5
      ⟨20823, 21847, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_107 :
    pcp119_odBoxOk 5
      ⟨21847, 22871, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_108 :
    pcp119_odBoxOk 5
      ⟨45742, 47447, 1024, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od5_s1_109 :
    pcp119_odBoxOk 5
      ⟨47447, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp119_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨3377, 3379, 512, 48, 12, 1, false⟩, ⟨3379, 3383, 512, 42, 12, 1, false⟩,
   ⟨3383, 3391, 512, 42, 12, 1, false⟩, ⟨3391, 3399, 512, 42, 12, 1, false⟩,
   ⟨3399, 3415, 512, 42, 14, 1, false⟩, ⟨3415, 3431, 512, 42, 12, 1, false⟩,
   ⟨3431, 3447, 512, 42, 11, 1, false⟩, ⟨3447, 3463, 512, 42, 11, 1, false⟩,
   ⟨3463, 3479, 512, 42, 10, 1, false⟩, ⟨3479, 3495, 512, 42, 10, 1, false⟩,
   ⟨3495, 3511, 512, 42, 10, 1, false⟩, ⟨3511, 3527, 512, 42, 10, 1, false⟩,
   ⟨3527, 3559, 512, 42, 12, 1, false⟩, ⟨3559, 3591, 512, 42, 11, 1, false⟩,
   ⟨3591, 3623, 512, 41, 11, 1, false⟩, ⟨3623, 3655, 512, 41, 10, 1, false⟩,
   ⟨3655, 3687, 512, 41, 10, 1, false⟩, ⟨3687, 3719, 512, 41, 10, 1, false⟩,
   ⟨3719, 3751, 512, 41, 10, 1, false⟩, ⟨3751, 3783, 512, 41, 10, 1, false⟩,
   ⟨3783, 3815, 512, 41, 10, 1, false⟩, ⟨3815, 3847, 512, 41, 10, 1, false⟩,
   ⟨3847, 3879, 512, 41, 10, 1, false⟩, ⟨3879, 3911, 512, 41, 10, 1, false⟩,
   ⟨3911, 3943, 512, 41, 10, 1, false⟩, ⟨3943, 3975, 512, 41, 10, 1, false⟩,
   ⟨3975, 4007, 512, 41, 11, 1, false⟩, ⟨4007, 4039, 512, 41, 11, 1, false⟩,
   ⟨4039, 4071, 512, 41, 12, 1, false⟩, ⟨4071, 4103, 512, 41, 13, 1, false⟩,
   ⟨4103, 4119, 512, 40, 9, 1, false⟩, ⟨4119, 4135, 512, 40, 9, 1, false⟩,
   ⟨4135, 4151, 512, 40, 9, 1, false⟩, ⟨4151, 4167, 512, 40, 9, 1, false⟩,
   ⟨4167, 4183, 512, 40, 9, 1, false⟩, ⟨4183, 4199, 512, 40, 9, 1, false⟩,
   ⟨4199, 4215, 512, 40, 9, 1, false⟩, ⟨4215, 4231, 512, 40, 9, 1, false⟩,
   ⟨4231, 4247, 512, 40, 9, 1, false⟩, ⟨4247, 4279, 512, 40, 12, 1, false⟩,
   ⟨4279, 4311, 512, 40, 11, 1, false⟩, ⟨4311, 4343, 512, 40, 10, 1, false⟩,
   ⟨4343, 4375, 512, 40, 10, 1, false⟩, ⟨4375, 4407, 512, 40, 10, 1, false⟩,
   ⟨4407, 4439, 512, 40, 9, 1, false⟩, ⟨4439, 4471, 512, 40, 9, 1, false⟩,
   ⟨4471, 4503, 512, 40, 9, 1, false⟩, ⟨4503, 4535, 512, 40, 8, 1, false⟩,
   ⟨4535, 4567, 512, 40, 8, 1, false⟩, ⟨4567, 4599, 512, 40, 8, 1, false⟩,
   ⟨4599, 4631, 512, 40, 8, 1, false⟩, ⟨4631, 4663, 512, 39, 8, 1, false⟩,
   ⟨4663, 4695, 512, 39, 7, 1, false⟩, ⟨4695, 4759, 512, 39, 11, 1, false⟩,
   ⟨4759, 4823, 512, 39, 9, 1, false⟩, ⟨4823, 4887, 512, 39, 8, 1, false⟩,
   ⟨4887, 4951, 512, 39, 8, 1, false⟩, ⟨4951, 5015, 512, 39, 7, 1, false⟩,
   ⟨5015, 5079, 512, 39, 7, 1, false⟩, ⟨5079, 5143, 512, 39, 7, 1, false⟩]
def pcp119_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨5143, 5207, 512, 38, 7, 1, false⟩, ⟨5207, 5271, 512, 38, 7, 1, false⟩,
   ⟨5271, 5335, 512, 38, 6, 1, false⟩, ⟨5335, 5399, 512, 38, 6, 1, false⟩,
   ⟨5399, 5463, 512, 38, 6, 1, false⟩, ⟨5463, 5591, 512, 38, 9, 1, false⟩,
   ⟨5591, 5719, 512, 38, 7, 1, false⟩, ⟨5719, 5847, 512, 37, 7, 1, false⟩,
   ⟨5847, 5975, 512, 37, 7, 1, false⟩, ⟨5975, 6103, 512, 37, 6, 1, false⟩,
   ⟨6103, 6231, 512, 37, 6, 1, false⟩, ⟨6231, 6359, 512, 36, 6, 1, false⟩,
   ⟨6359, 6487, 512, 36, 5, 1, false⟩, ⟨6487, 6615, 512, 36, 5, 1, false⟩,
   ⟨6615, 6743, 512, 36, 5, 1, false⟩, ⟨6743, 6871, 512, 35, 5, 1, false⟩,
   ⟨6871, 6999, 512, 35, 5, 1, false⟩, ⟨6999, 7255, 512, 35, 8, 1, false⟩,
   ⟨7255, 7511, 512, 34, 7, 1, false⟩, ⟨7511, 7767, 512, 34, 6, 1, false⟩,
   ⟨7767, 8023, 512, 33, 6, 1, false⟩, ⟨8023, 8279, 512, 33, 5, 1, false⟩,
   ⟨8279, 8535, 512, 32, 5, 1, false⟩, ⟨8535, 8791, 512, 32, 5, 1, false⟩,
   ⟨8791, 9047, 512, 31, 5, 1, false⟩, ⟨9047, 9303, 512, 31, 5, 1, false⟩,
   ⟨9303, 9559, 512, 30, 5, 1, false⟩, ⟨9559, 9815, 512, 30, 6, 0, false⟩,
   ⟨9815, 10071, 512, 29, 5, 0, false⟩, ⟨10071, 10583, 512, 29, 8, 1, false⟩,
   ⟨10583, 11095, 512, 28, 6, 1, false⟩, ⟨11095, 11607, 512, 27, 6, 1, false⟩,
   ⟨11607, 12119, 512, 26, 6, 0, false⟩, ⟨12119, 12631, 512, 25, 5, 0, false⟩,
   ⟨12631, 13143, 512, 24, 5, 0, false⟩, ⟨13143, 13655, 512, 23, 5, 0, false⟩,
   ⟨13655, 14167, 512, 22, 5, 0, false⟩, ⟨14167, 14679, 512, 21, 4, 0, false⟩,
   ⟨14679, 15191, 512, 20, 4, 0, false⟩, ⟨15191, 15703, 512, 19, 4, 0, false⟩,
   ⟨15703, 16215, 512, 18, 4, 0, false⟩, ⟨16215, 16727, 512, 17, 4, 0, false⟩,
   ⟨16727, 17751, 512, 16, 6, 1, false⟩, ⟨17751, 18775, 512, 14, 6, 0, false⟩,
   ⟨18775, 19799, 512, 12, 5, 0, false⟩, ⟨19799, 20823, 512, 10, 5, 0, false⟩,
   ⟨20823, 21847, 512, 8, 5, 0, false⟩, ⟨21847, 22871, 512, 6, 4, 0, false⟩,
   ⟨45742, 47447, 1024, 4, 4, 0, false⟩, ⟨47447, 49152, 1024, 2, 2, 0, false⟩]
def pcp119_od5_s1_boxes : List OddFastBox :=
  pcp119_od5_s1_boxes_c0 ++ pcp119_od5_s1_boxes_c1
private theorem pcp119_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 5 48 1 49152 1024
      5143 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 5 48 1 49152 1024
      3377 512 (pcp119_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_59 <|
  hr
private theorem pcp119_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 5 48 1 49152 1024
      5143 512 pcp119_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od5_s1_109 <|
  checkOddSegFast_nil (by decide)
theorem pcp119_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 5 48 1 49152 1024
      3377 512 pcp119_od5_s1_boxes = true :=
  pcp119_od5_s1_ok_s0 <|
  pcp119_od5_s1_ok_last

theorem pcp119_od5_s1 :
    OnRect 1024 1027 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp119_alpha 48 1 5
        3377 512 49152 1024) :=
  pcp119_oddSeg 5 3377 512 (by decide) 49152 1024 (by decide)
    pcp119_od5_s1_boxes rfl pcp119_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
