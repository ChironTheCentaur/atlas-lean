/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP055Core

/-!
# Parent Odd Continuum Chunk 3 for `[129/250,517/1000]x[961/800,969/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp055_od3_s0_0 :
    pcp055_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_1 :
    pcp055_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_2 :
    pcp055_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_3 :
    pcp055_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_4 :
    pcp055_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_5 :
    pcp055_odBoxOk 3
      ⟨133, 134, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_6 :
    pcp055_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_7 :
    pcp055_odBoxOk 3
      ⟨270, 271, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_8 :
    pcp055_odBoxOk 3
      ⟨271, 272, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_9 :
    pcp055_odBoxOk 3
      ⟨544, 545, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp055_od3_s0_10 :
    pcp055_odBoxOk 3
      ⟨2180, 2181, 512, 50, 17, 4, true⟩ = true := by
  decide +kernel
def pcp055_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 14, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 4, true⟩, ⟨270, 271, 64, 44, 14, 1, true⟩,
   ⟨271, 272, 64, 44, 14, 4, true⟩, ⟨544, 545, 128, 44, 15, 4, true⟩,
   ⟨2180, 2181, 512, 50, 17, 4, true⟩]
theorem pcp055_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 3 48 1 2181 512 128 32 pcp055_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp055_od3_s0 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 3
        128 32 2181 512) :=
  pcp055_oddSeg 3 128 32 (by decide) 2181 512 (by decide)
    pcp055_od3_s0_boxes rfl pcp055_od3_s0_ok

theorem pcp055_od3_s1_0 :
    pcp055_odBoxOk 3
      ⟨2501, 2503, 512, 50, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_1 :
    pcp055_odBoxOk 3
      ⟨2503, 2507, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_2 :
    pcp055_odBoxOk 3
      ⟨2507, 2515, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_3 :
    pcp055_odBoxOk 3
      ⟨2515, 2531, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_4 :
    pcp055_odBoxOk 3
      ⟨2531, 2547, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_5 :
    pcp055_odBoxOk 3
      ⟨2547, 2563, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_6 :
    pcp055_odBoxOk 3
      ⟨2563, 2579, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_7 :
    pcp055_odBoxOk 3
      ⟨2579, 2595, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_8 :
    pcp055_odBoxOk 3
      ⟨2595, 2627, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_9 :
    pcp055_odBoxOk 3
      ⟨2627, 2659, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_10 :
    pcp055_odBoxOk 3
      ⟨2659, 2691, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_11 :
    pcp055_odBoxOk 3
      ⟨2691, 2723, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_12 :
    pcp055_odBoxOk 3
      ⟨2723, 2755, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_13 :
    pcp055_odBoxOk 3
      ⟨2755, 2787, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_14 :
    pcp055_odBoxOk 3
      ⟨2787, 2819, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_15 :
    pcp055_odBoxOk 3
      ⟨2819, 2851, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_16 :
    pcp055_odBoxOk 3
      ⟨2851, 2883, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_17 :
    pcp055_odBoxOk 3
      ⟨2883, 2915, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_18 :
    pcp055_odBoxOk 3
      ⟨2915, 2947, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_19 :
    pcp055_odBoxOk 3
      ⟨2947, 2979, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_20 :
    pcp055_odBoxOk 3
      ⟨2979, 3011, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_21 :
    pcp055_odBoxOk 3
      ⟨3011, 3043, 512, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_22 :
    pcp055_odBoxOk 3
      ⟨3043, 3107, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_23 :
    pcp055_odBoxOk 3
      ⟨3107, 3171, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_24 :
    pcp055_odBoxOk 3
      ⟨3171, 3235, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_25 :
    pcp055_odBoxOk 3
      ⟨3235, 3299, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_26 :
    pcp055_odBoxOk 3
      ⟨3299, 3363, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_27 :
    pcp055_odBoxOk 3
      ⟨3363, 3427, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_28 :
    pcp055_odBoxOk 3
      ⟨3427, 3491, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_29 :
    pcp055_odBoxOk 3
      ⟨3491, 3555, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_30 :
    pcp055_odBoxOk 3
      ⟨3555, 3619, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_31 :
    pcp055_odBoxOk 3
      ⟨3619, 3683, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_32 :
    pcp055_odBoxOk 3
      ⟨3683, 3715, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_33 :
    pcp055_odBoxOk 3
      ⟨3715, 3747, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_34 :
    pcp055_odBoxOk 3
      ⟨3747, 3779, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_35 :
    pcp055_odBoxOk 3
      ⟨3779, 3811, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_36 :
    pcp055_odBoxOk 3
      ⟨3811, 3843, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_37 :
    pcp055_odBoxOk 3
      ⟨3843, 3875, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_38 :
    pcp055_odBoxOk 3
      ⟨3875, 3907, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_39 :
    pcp055_odBoxOk 3
      ⟨3907, 3939, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_40 :
    pcp055_odBoxOk 3
      ⟨3939, 3971, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_41 :
    pcp055_odBoxOk 3
      ⟨3971, 4003, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_42 :
    pcp055_odBoxOk 3
      ⟨4003, 4035, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_43 :
    pcp055_odBoxOk 3
      ⟨4035, 4067, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_44 :
    pcp055_odBoxOk 3
      ⟨4067, 4099, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_45 :
    pcp055_odBoxOk 3
      ⟨4099, 4131, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_46 :
    pcp055_odBoxOk 3
      ⟨4131, 4163, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_47 :
    pcp055_odBoxOk 3
      ⟨4163, 4195, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_48 :
    pcp055_odBoxOk 3
      ⟨4195, 4227, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_49 :
    pcp055_odBoxOk 3
      ⟨4227, 4259, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_50 :
    pcp055_odBoxOk 3
      ⟨4259, 4291, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_51 :
    pcp055_odBoxOk 3
      ⟨4291, 4323, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_52 :
    pcp055_odBoxOk 3
      ⟨4323, 4355, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_53 :
    pcp055_odBoxOk 3
      ⟨4355, 4387, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_54 :
    pcp055_odBoxOk 3
      ⟨4387, 4419, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_55 :
    pcp055_odBoxOk 3
      ⟨4419, 4483, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_56 :
    pcp055_odBoxOk 3
      ⟨4483, 4547, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_57 :
    pcp055_odBoxOk 3
      ⟨4547, 4611, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_58 :
    pcp055_odBoxOk 3
      ⟨4611, 4675, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_59 :
    pcp055_odBoxOk 3
      ⟨4675, 4739, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_60 :
    pcp055_odBoxOk 3
      ⟨4739, 4803, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_61 :
    pcp055_odBoxOk 3
      ⟨4803, 4867, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_62 :
    pcp055_odBoxOk 3
      ⟨4867, 4931, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_63 :
    pcp055_odBoxOk 3
      ⟨4931, 4995, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_64 :
    pcp055_odBoxOk 3
      ⟨4995, 5059, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_65 :
    pcp055_odBoxOk 3
      ⟨5059, 5123, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_66 :
    pcp055_odBoxOk 3
      ⟨5123, 5187, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_67 :
    pcp055_odBoxOk 3
      ⟨5187, 5251, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_68 :
    pcp055_odBoxOk 3
      ⟨5251, 5315, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_69 :
    pcp055_odBoxOk 3
      ⟨5315, 5443, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_70 :
    pcp055_odBoxOk 3
      ⟨5443, 5571, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_71 :
    pcp055_odBoxOk 3
      ⟨5571, 5699, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_72 :
    pcp055_odBoxOk 3
      ⟨5699, 5827, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_73 :
    pcp055_odBoxOk 3
      ⟨5827, 5955, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_74 :
    pcp055_odBoxOk 3
      ⟨5955, 6083, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_75 :
    pcp055_odBoxOk 3
      ⟨6083, 6211, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_76 :
    pcp055_odBoxOk 3
      ⟨6211, 6339, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_77 :
    pcp055_odBoxOk 3
      ⟨6339, 6467, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_78 :
    pcp055_odBoxOk 3
      ⟨6467, 6595, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_79 :
    pcp055_odBoxOk 3
      ⟨6595, 6723, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_80 :
    pcp055_odBoxOk 3
      ⟨6723, 6851, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_81 :
    pcp055_odBoxOk 3
      ⟨6851, 6979, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_82 :
    pcp055_odBoxOk 3
      ⟨6979, 7235, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_83 :
    pcp055_odBoxOk 3
      ⟨7235, 7491, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_84 :
    pcp055_odBoxOk 3
      ⟨7491, 7747, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_85 :
    pcp055_odBoxOk 3
      ⟨7747, 8003, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_86 :
    pcp055_odBoxOk 3
      ⟨8003, 8259, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_87 :
    pcp055_odBoxOk 3
      ⟨8259, 8515, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_88 :
    pcp055_odBoxOk 3
      ⟨8515, 8771, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_89 :
    pcp055_odBoxOk 3
      ⟨8771, 9027, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_90 :
    pcp055_odBoxOk 3
      ⟨9027, 9283, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_91 :
    pcp055_odBoxOk 3
      ⟨9283, 9539, 512, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_92 :
    pcp055_odBoxOk 3
      ⟨9539, 9795, 512, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_93 :
    pcp055_odBoxOk 3
      ⟨9795, 10051, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_94 :
    pcp055_odBoxOk 3
      ⟨10051, 10307, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_95 :
    pcp055_odBoxOk 3
      ⟨10307, 10563, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_96 :
    pcp055_odBoxOk 3
      ⟨10563, 11075, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_97 :
    pcp055_odBoxOk 3
      ⟨11075, 11587, 512, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_98 :
    pcp055_odBoxOk 3
      ⟨11587, 12099, 512, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_99 :
    pcp055_odBoxOk 3
      ⟨12099, 12611, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_100 :
    pcp055_odBoxOk 3
      ⟨12611, 13123, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_101 :
    pcp055_odBoxOk 3
      ⟨13123, 13635, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_102 :
    pcp055_odBoxOk 3
      ⟨13635, 14147, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_103 :
    pcp055_odBoxOk 3
      ⟨14147, 14659, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_104 :
    pcp055_odBoxOk 3
      ⟨14659, 15171, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_105 :
    pcp055_odBoxOk 3
      ⟨15171, 15683, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_106 :
    pcp055_odBoxOk 3
      ⟨15683, 16195, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_107 :
    pcp055_odBoxOk 3
      ⟨16195, 16707, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_108 :
    pcp055_odBoxOk 3
      ⟨16707, 17219, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_109 :
    pcp055_odBoxOk 3
      ⟨17219, 17731, 512, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_110 :
    pcp055_odBoxOk 3
      ⟨17731, 18755, 512, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_111 :
    pcp055_odBoxOk 3
      ⟨18755, 19779, 512, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_112 :
    pcp055_odBoxOk 3
      ⟨19779, 20803, 512, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_113 :
    pcp055_odBoxOk 3
      ⟨20803, 21827, 512, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_114 :
    pcp055_odBoxOk 3
      ⟨21827, 22851, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_115 :
    pcp055_odBoxOk 3
      ⟨45702, 47427, 1024, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp055_od3_s1_116 :
    pcp055_odBoxOk 3
      ⟨47427, 49152, 1024, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp055_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2501, 2503, 512, 50, 13, 1, false⟩, ⟨2503, 2507, 512, 44, 13, 1, false⟩,
   ⟨2507, 2515, 512, 44, 13, 1, false⟩, ⟨2515, 2531, 512, 44, 14, 1, false⟩,
   ⟨2531, 2547, 512, 44, 12, 1, false⟩, ⟨2547, 2563, 512, 44, 11, 1, false⟩,
   ⟨2563, 2579, 512, 43, 11, 1, false⟩, ⟨2579, 2595, 512, 43, 10, 1, false⟩,
   ⟨2595, 2627, 512, 43, 12, 1, false⟩, ⟨2627, 2659, 512, 43, 11, 1, false⟩,
   ⟨2659, 2691, 512, 43, 10, 1, false⟩, ⟨2691, 2723, 512, 43, 10, 1, false⟩,
   ⟨2723, 2755, 512, 43, 10, 1, false⟩, ⟨2755, 2787, 512, 43, 9, 1, false⟩,
   ⟨2787, 2819, 512, 43, 9, 1, false⟩, ⟨2819, 2851, 512, 43, 9, 1, false⟩,
   ⟨2851, 2883, 512, 43, 9, 1, false⟩, ⟨2883, 2915, 512, 43, 9, 1, false⟩,
   ⟨2915, 2947, 512, 43, 9, 1, false⟩, ⟨2947, 2979, 512, 43, 9, 1, false⟩,
   ⟨2979, 3011, 512, 43, 8, 1, false⟩, ⟨3011, 3043, 512, 43, 8, 1, false⟩,
   ⟨3043, 3107, 512, 43, 12, 1, false⟩, ⟨3107, 3171, 512, 42, 11, 1, false⟩,
   ⟨3171, 3235, 512, 42, 10, 1, false⟩, ⟨3235, 3299, 512, 42, 10, 1, false⟩,
   ⟨3299, 3363, 512, 42, 10, 1, false⟩, ⟨3363, 3427, 512, 42, 10, 1, false⟩,
   ⟨3427, 3491, 512, 42, 10, 1, false⟩, ⟨3491, 3555, 512, 42, 10, 1, false⟩,
   ⟨3555, 3619, 512, 42, 10, 1, false⟩, ⟨3619, 3683, 512, 41, 11, 1, false⟩,
   ⟨3683, 3715, 512, 41, 8, 1, false⟩, ⟨3715, 3747, 512, 41, 8, 1, false⟩,
   ⟨3747, 3779, 512, 41, 8, 1, false⟩, ⟨3779, 3811, 512, 41, 8, 1, false⟩,
   ⟨3811, 3843, 512, 41, 8, 1, false⟩, ⟨3843, 3875, 512, 41, 8, 1, false⟩,
   ⟨3875, 3907, 512, 41, 8, 1, false⟩, ⟨3907, 3939, 512, 41, 8, 1, false⟩,
   ⟨3939, 3971, 512, 41, 8, 1, false⟩, ⟨3971, 4003, 512, 41, 8, 1, false⟩,
   ⟨4003, 4035, 512, 41, 8, 1, false⟩, ⟨4035, 4067, 512, 41, 8, 1, false⟩,
   ⟨4067, 4099, 512, 41, 8, 1, false⟩, ⟨4099, 4131, 512, 40, 8, 1, false⟩,
   ⟨4131, 4163, 512, 40, 8, 1, false⟩, ⟨4163, 4195, 512, 40, 8, 1, false⟩,
   ⟨4195, 4227, 512, 40, 8, 1, false⟩, ⟨4227, 4259, 512, 40, 8, 1, false⟩,
   ⟨4259, 4291, 512, 40, 8, 1, false⟩, ⟨4291, 4323, 512, 40, 7, 1, false⟩,
   ⟨4323, 4355, 512, 40, 7, 1, false⟩, ⟨4355, 4387, 512, 40, 7, 1, false⟩,
   ⟨4387, 4419, 512, 40, 7, 1, false⟩, ⟨4419, 4483, 512, 40, 11, 1, false⟩,
   ⟨4483, 4547, 512, 40, 9, 1, false⟩, ⟨4547, 4611, 512, 40, 9, 1, false⟩,
   ⟨4611, 4675, 512, 39, 8, 1, false⟩, ⟨4675, 4739, 512, 39, 8, 1, false⟩]
def pcp055_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨4739, 4803, 512, 39, 7, 1, false⟩, ⟨4803, 4867, 512, 39, 7, 1, false⟩,
   ⟨4867, 4931, 512, 39, 7, 1, false⟩, ⟨4931, 4995, 512, 39, 7, 1, false⟩,
   ⟨4995, 5059, 512, 39, 7, 1, false⟩, ⟨5059, 5123, 512, 39, 6, 1, false⟩,
   ⟨5123, 5187, 512, 38, 6, 1, false⟩, ⟨5187, 5251, 512, 38, 6, 1, false⟩,
   ⟨5251, 5315, 512, 38, 6, 1, false⟩, ⟨5315, 5443, 512, 38, 9, 1, false⟩,
   ⟨5443, 5571, 512, 38, 7, 1, false⟩, ⟨5571, 5699, 512, 38, 7, 1, false⟩,
   ⟨5699, 5827, 512, 37, 7, 1, false⟩, ⟨5827, 5955, 512, 37, 6, 1, false⟩,
   ⟨5955, 6083, 512, 37, 6, 1, false⟩, ⟨6083, 6211, 512, 37, 5, 1, false⟩,
   ⟨6211, 6339, 512, 36, 5, 1, false⟩, ⟨6339, 6467, 512, 36, 5, 1, false⟩,
   ⟨6467, 6595, 512, 36, 5, 1, false⟩, ⟨6595, 6723, 512, 36, 5, 1, false⟩,
   ⟨6723, 6851, 512, 35, 5, 1, false⟩, ⟨6851, 6979, 512, 35, 5, 1, false⟩,
   ⟨6979, 7235, 512, 35, 8, 1, false⟩, ⟨7235, 7491, 512, 34, 6, 1, false⟩,
   ⟨7491, 7747, 512, 34, 6, 1, false⟩, ⟨7747, 8003, 512, 33, 5, 1, false⟩,
   ⟨8003, 8259, 512, 33, 5, 1, false⟩, ⟨8259, 8515, 512, 32, 5, 1, false⟩,
   ⟨8515, 8771, 512, 32, 5, 1, false⟩, ⟨8771, 9027, 512, 31, 5, 1, false⟩,
   ⟨9027, 9283, 512, 31, 5, 1, false⟩, ⟨9283, 9539, 512, 30, 7, 0, false⟩,
   ⟨9539, 9795, 512, 30, 5, 0, false⟩, ⟨9795, 10051, 512, 29, 5, 0, false⟩,
   ⟨10051, 10307, 512, 29, 5, 0, false⟩, ⟨10307, 10563, 512, 28, 5, 0, false⟩,
   ⟨10563, 11075, 512, 28, 6, 1, false⟩, ⟨11075, 11587, 512, 27, 5, 1, false⟩,
   ⟨11587, 12099, 512, 26, 7, 0, false⟩, ⟨12099, 12611, 512, 25, 5, 0, false⟩,
   ⟨12611, 13123, 512, 24, 5, 0, false⟩, ⟨13123, 13635, 512, 23, 5, 0, false⟩,
   ⟨13635, 14147, 512, 22, 5, 0, false⟩, ⟨14147, 14659, 512, 21, 4, 0, false⟩,
   ⟨14659, 15171, 512, 20, 4, 0, false⟩, ⟨15171, 15683, 512, 19, 4, 0, false⟩,
   ⟨15683, 16195, 512, 18, 4, 0, false⟩, ⟨16195, 16707, 512, 17, 4, 0, false⟩,
   ⟨16707, 17219, 512, 16, 4, 0, false⟩, ⟨17219, 17731, 512, 15, 4, 0, false⟩,
   ⟨17731, 18755, 512, 14, 6, 1, false⟩, ⟨18755, 19779, 512, 12, 6, 0, false⟩,
   ⟨19779, 20803, 512, 10, 5, 0, false⟩, ⟨20803, 21827, 512, 8, 5, 0, false⟩,
   ⟨21827, 22851, 512, 6, 4, 0, false⟩, ⟨45702, 47427, 1024, 4, 3, 0, false⟩,
   ⟨47427, 49152, 1024, 2, 2, 0, false⟩]
def pcp055_od3_s1_boxes : List OddFastBox :=
  pcp055_od3_s1_boxes_c0 ++ pcp055_od3_s1_boxes_c1
private theorem pcp055_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 3 48 1 49152 1024
      4739 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 3 48 1 49152 1024
      2501 512 (pcp055_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_59 <|
  hr
private theorem pcp055_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 3 48 1 49152 1024
      4739 512 pcp055_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp055_od3_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp055_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp055_pPos pcp055_pNeg pcp055_pPosCol pcp055_pNegCol
      2064 2068 4805 4845 4000 3 48 1 49152 1024
      2501 512 pcp055_od3_s1_boxes = true :=
  pcp055_od3_s1_ok_s0 <|
  pcp055_od3_s1_ok_last

theorem pcp055_od3_s1 :
    OnRect 2064 2068 4805 4845 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp055_alpha 48 1 3
        2501 512 49152 1024) :=
  pcp055_oddSeg 3 2501 512 (by decide) 49152 1024 (by decide)
    pcp055_od3_s1_boxes rfl pcp055_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
