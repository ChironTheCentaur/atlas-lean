/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP069Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[63/50,1269/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp069_od3_s0_0 :
    pcp069_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_1 :
    pcp069_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_2 :
    pcp069_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_3 :
    pcp069_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_4 :
    pcp069_odBoxOk 3
      ⟨132, 133, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_5 :
    pcp069_odBoxOk 3
      ⟨266, 267, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_6 :
    pcp069_odBoxOk 3
      ⟨267, 268, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_7 :
    pcp069_odBoxOk 3
      ⟨536, 537, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_8 :
    pcp069_odBoxOk 3
      ⟨1074, 1075, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp069_od3_s0_9 :
    pcp069_odBoxOk 3
      ⟨2150, 2151, 512, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp069_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 12, 1, true⟩, ⟨129, 130, 32, 44, 12, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 16, 1, true⟩, ⟨266, 267, 64, 44, 14, 1, true⟩,
   ⟨267, 268, 64, 44, 14, 4, true⟩, ⟨536, 537, 128, 44, 14, 4, true⟩,
   ⟨1074, 1075, 256, 50, 15, 4, true⟩, ⟨2150, 2151, 512, 50, 16, 5, true⟩]
theorem pcp069_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 3 48 1 2151 512 128 32 pcp069_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp069_od3_s0 :
    OnRect 2585 2592 6300 6345 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp069_alpha 48 1 3
        128 32 2151 512) :=
  pcp069_oddSeg 3 128 32 (by decide) 2151 512 (by decide)
    pcp069_od3_s0_boxes rfl pcp069_od3_s0_ok

theorem pcp069_od3_s1_0 :
    pcp069_odBoxOk 3
      ⟨2695, 2697, 512, 49, 18, 2, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_1 :
    pcp069_odBoxOk 3
      ⟨2697, 2701, 512, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_2 :
    pcp069_odBoxOk 3
      ⟨2701, 2709, 512, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_3 :
    pcp069_odBoxOk 3
      ⟨2709, 2717, 512, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_4 :
    pcp069_odBoxOk 3
      ⟨2717, 2725, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_5 :
    pcp069_odBoxOk 3
      ⟨2725, 2733, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_6 :
    pcp069_odBoxOk 3
      ⟨2733, 2741, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_7 :
    pcp069_odBoxOk 3
      ⟨2741, 2757, 512, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_8 :
    pcp069_odBoxOk 3
      ⟨2757, 2773, 512, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_9 :
    pcp069_odBoxOk 3
      ⟨2773, 2789, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_10 :
    pcp069_odBoxOk 3
      ⟨2789, 2805, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_11 :
    pcp069_odBoxOk 3
      ⟨2805, 2821, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_12 :
    pcp069_odBoxOk 3
      ⟨2821, 2837, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_13 :
    pcp069_odBoxOk 3
      ⟨2837, 2853, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_14 :
    pcp069_odBoxOk 3
      ⟨2853, 2869, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_15 :
    pcp069_odBoxOk 3
      ⟨2869, 2885, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_16 :
    pcp069_odBoxOk 3
      ⟨2885, 2901, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_17 :
    pcp069_odBoxOk 3
      ⟨2901, 2917, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_18 :
    pcp069_odBoxOk 3
      ⟨2917, 2933, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_19 :
    pcp069_odBoxOk 3
      ⟨2933, 2949, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_20 :
    pcp069_odBoxOk 3
      ⟨2949, 2965, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_21 :
    pcp069_odBoxOk 3
      ⟨2965, 2981, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_22 :
    pcp069_odBoxOk 3
      ⟨2981, 2997, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_23 :
    pcp069_odBoxOk 3
      ⟨2997, 3013, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_24 :
    pcp069_odBoxOk 3
      ⟨3013, 3029, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_25 :
    pcp069_odBoxOk 3
      ⟨3029, 3045, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_26 :
    pcp069_odBoxOk 3
      ⟨3045, 3061, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_27 :
    pcp069_odBoxOk 3
      ⟨3061, 3077, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_28 :
    pcp069_odBoxOk 3
      ⟨3077, 3093, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_29 :
    pcp069_odBoxOk 3
      ⟨3093, 3109, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_30 :
    pcp069_odBoxOk 3
      ⟨3109, 3125, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_31 :
    pcp069_odBoxOk 3
      ⟨3125, 3141, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_32 :
    pcp069_odBoxOk 3
      ⟨3141, 3157, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_33 :
    pcp069_odBoxOk 3
      ⟨3157, 3173, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_34 :
    pcp069_odBoxOk 3
      ⟨3173, 3189, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_35 :
    pcp069_odBoxOk 3
      ⟨3189, 3205, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_36 :
    pcp069_odBoxOk 3
      ⟨3205, 3221, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_37 :
    pcp069_odBoxOk 3
      ⟨3221, 3237, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_38 :
    pcp069_odBoxOk 3
      ⟨3237, 3253, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_39 :
    pcp069_odBoxOk 3
      ⟨3253, 3269, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_40 :
    pcp069_odBoxOk 3
      ⟨3269, 3301, 512, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_41 :
    pcp069_odBoxOk 3
      ⟨3301, 3333, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_42 :
    pcp069_odBoxOk 3
      ⟨3333, 3365, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_43 :
    pcp069_odBoxOk 3
      ⟨3365, 3397, 512, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_44 :
    pcp069_odBoxOk 3
      ⟨3397, 3429, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_45 :
    pcp069_odBoxOk 3
      ⟨3429, 3461, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_46 :
    pcp069_odBoxOk 3
      ⟨3461, 3493, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_47 :
    pcp069_odBoxOk 3
      ⟨3493, 3525, 512, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_48 :
    pcp069_odBoxOk 3
      ⟨3525, 3557, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_49 :
    pcp069_odBoxOk 3
      ⟨3557, 3589, 512, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_50 :
    pcp069_odBoxOk 3
      ⟨3589, 3621, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_51 :
    pcp069_odBoxOk 3
      ⟨3621, 3653, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_52 :
    pcp069_odBoxOk 3
      ⟨3653, 3685, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_53 :
    pcp069_odBoxOk 3
      ⟨3685, 3717, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_54 :
    pcp069_odBoxOk 3
      ⟨3717, 3749, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_55 :
    pcp069_odBoxOk 3
      ⟨3749, 3781, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_56 :
    pcp069_odBoxOk 3
      ⟨3781, 3813, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_57 :
    pcp069_odBoxOk 3
      ⟨3813, 3845, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_58 :
    pcp069_odBoxOk 3
      ⟨3845, 3877, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_59 :
    pcp069_odBoxOk 3
      ⟨3877, 3909, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_60 :
    pcp069_odBoxOk 3
      ⟨3909, 3941, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_61 :
    pcp069_odBoxOk 3
      ⟨3941, 3973, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_62 :
    pcp069_odBoxOk 3
      ⟨3973, 4005, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_63 :
    pcp069_odBoxOk 3
      ⟨4005, 4037, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_64 :
    pcp069_odBoxOk 3
      ⟨4037, 4069, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_65 :
    pcp069_odBoxOk 3
      ⟨4069, 4101, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_66 :
    pcp069_odBoxOk 3
      ⟨4101, 4133, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_67 :
    pcp069_odBoxOk 3
      ⟨4133, 4165, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_68 :
    pcp069_odBoxOk 3
      ⟨4165, 4197, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_69 :
    pcp069_odBoxOk 3
      ⟨4197, 4261, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_70 :
    pcp069_odBoxOk 3
      ⟨4261, 4325, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_71 :
    pcp069_odBoxOk 3
      ⟨4325, 4389, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_72 :
    pcp069_odBoxOk 3
      ⟨4389, 4453, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_73 :
    pcp069_odBoxOk 3
      ⟨4453, 4517, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_74 :
    pcp069_odBoxOk 3
      ⟨4517, 4581, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_75 :
    pcp069_odBoxOk 3
      ⟨4581, 4645, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_76 :
    pcp069_odBoxOk 3
      ⟨4645, 4709, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_77 :
    pcp069_odBoxOk 3
      ⟨4709, 4773, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_78 :
    pcp069_odBoxOk 3
      ⟨4773, 4837, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_79 :
    pcp069_odBoxOk 3
      ⟨4837, 4901, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_80 :
    pcp069_odBoxOk 3
      ⟨4901, 4965, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_81 :
    pcp069_odBoxOk 3
      ⟨4965, 5029, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_82 :
    pcp069_odBoxOk 3
      ⟨5029, 5093, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_83 :
    pcp069_odBoxOk 3
      ⟨5093, 5157, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_84 :
    pcp069_odBoxOk 3
      ⟨5157, 5221, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_85 :
    pcp069_odBoxOk 3
      ⟨5221, 5285, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_86 :
    pcp069_odBoxOk 3
      ⟨5285, 5413, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_87 :
    pcp069_odBoxOk 3
      ⟨5413, 5541, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_88 :
    pcp069_odBoxOk 3
      ⟨5541, 5669, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_89 :
    pcp069_odBoxOk 3
      ⟨5669, 5797, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_90 :
    pcp069_odBoxOk 3
      ⟨5797, 5925, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_91 :
    pcp069_odBoxOk 3
      ⟨5925, 6053, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_92 :
    pcp069_odBoxOk 3
      ⟨6053, 6181, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_93 :
    pcp069_odBoxOk 3
      ⟨6181, 6309, 512, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_94 :
    pcp069_odBoxOk 3
      ⟨6309, 6437, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_95 :
    pcp069_odBoxOk 3
      ⟨6437, 6565, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_96 :
    pcp069_odBoxOk 3
      ⟨6565, 6693, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_97 :
    pcp069_odBoxOk 3
      ⟨6693, 6821, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_98 :
    pcp069_odBoxOk 3
      ⟨6821, 6949, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_99 :
    pcp069_odBoxOk 3
      ⟨6949, 7077, 512, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_100 :
    pcp069_odBoxOk 3
      ⟨7077, 7333, 512, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_101 :
    pcp069_odBoxOk 3
      ⟨7333, 7589, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_102 :
    pcp069_odBoxOk 3
      ⟨7589, 7845, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_103 :
    pcp069_odBoxOk 3
      ⟨7845, 8101, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_104 :
    pcp069_odBoxOk 3
      ⟨8101, 8357, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_105 :
    pcp069_odBoxOk 3
      ⟨8357, 8613, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_106 :
    pcp069_odBoxOk 3
      ⟨8613, 8869, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_107 :
    pcp069_odBoxOk 3
      ⟨8869, 9125, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_108 :
    pcp069_odBoxOk 3
      ⟨9125, 9381, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_109 :
    pcp069_odBoxOk 3
      ⟨9381, 9637, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_110 :
    pcp069_odBoxOk 3
      ⟨9637, 9893, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_111 :
    pcp069_odBoxOk 3
      ⟨9893, 10149, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_112 :
    pcp069_odBoxOk 3
      ⟨10149, 10405, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_113 :
    pcp069_odBoxOk 3
      ⟨10405, 10661, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_114 :
    pcp069_odBoxOk 3
      ⟨10661, 11173, 512, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_115 :
    pcp069_odBoxOk 3
      ⟨11173, 11685, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_116 :
    pcp069_odBoxOk 3
      ⟨11685, 12197, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_117 :
    pcp069_odBoxOk 3
      ⟨12197, 12709, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_118 :
    pcp069_odBoxOk 3
      ⟨12709, 13221, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_119 :
    pcp069_odBoxOk 3
      ⟨13221, 13733, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_120 :
    pcp069_odBoxOk 3
      ⟨13733, 14245, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_121 :
    pcp069_odBoxOk 3
      ⟨14245, 14757, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_122 :
    pcp069_odBoxOk 3
      ⟨14757, 15269, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_123 :
    pcp069_odBoxOk 3
      ⟨15269, 15781, 512, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_124 :
    pcp069_odBoxOk 3
      ⟨15781, 16293, 512, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_125 :
    pcp069_odBoxOk 3
      ⟨16293, 16805, 512, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_126 :
    pcp069_odBoxOk 3
      ⟨16805, 17317, 512, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_127 :
    pcp069_odBoxOk 3
      ⟨17317, 18341, 512, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_128 :
    pcp069_odBoxOk 3
      ⟨18341, 19365, 512, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_129 :
    pcp069_odBoxOk 3
      ⟨19365, 20389, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_130 :
    pcp069_odBoxOk 3
      ⟨20389, 21413, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_131 :
    pcp069_odBoxOk 3
      ⟨21413, 22437, 512, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_132 :
    pcp069_odBoxOk 3
      ⟨22437, 23461, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od3_s1_133 :
    pcp069_odBoxOk 3
      ⟨23461, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp069_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2695, 2697, 512, 49, 18, 2, false⟩, ⟨2697, 2701, 512, 43, 15, 2, false⟩,
   ⟨2701, 2709, 512, 43, 15, 2, false⟩, ⟨2709, 2717, 512, 43, 14, 1, false⟩,
   ⟨2717, 2725, 512, 43, 13, 1, false⟩, ⟨2725, 2733, 512, 43, 12, 1, false⟩,
   ⟨2733, 2741, 512, 43, 12, 1, false⟩, ⟨2741, 2757, 512, 43, 14, 2, false⟩,
   ⟨2757, 2773, 512, 43, 13, 1, false⟩, ⟨2773, 2789, 512, 43, 12, 1, false⟩,
   ⟨2789, 2805, 512, 43, 12, 1, false⟩, ⟨2805, 2821, 512, 43, 12, 1, false⟩,
   ⟨2821, 2837, 512, 43, 12, 1, false⟩, ⟨2837, 2853, 512, 43, 11, 1, false⟩,
   ⟨2853, 2869, 512, 43, 11, 1, false⟩, ⟨2869, 2885, 512, 43, 11, 1, false⟩,
   ⟨2885, 2901, 512, 43, 11, 1, false⟩, ⟨2901, 2917, 512, 43, 11, 1, false⟩,
   ⟨2917, 2933, 512, 43, 11, 1, false⟩, ⟨2933, 2949, 512, 43, 11, 1, false⟩,
   ⟨2949, 2965, 512, 43, 11, 1, false⟩, ⟨2965, 2981, 512, 43, 11, 1, false⟩,
   ⟨2981, 2997, 512, 43, 10, 1, false⟩, ⟨2997, 3013, 512, 43, 10, 1, false⟩,
   ⟨3013, 3029, 512, 43, 10, 1, false⟩, ⟨3029, 3045, 512, 43, 10, 1, false⟩,
   ⟨3045, 3061, 512, 43, 10, 1, false⟩, ⟨3061, 3077, 512, 43, 10, 1, false⟩,
   ⟨3077, 3093, 512, 42, 10, 1, false⟩, ⟨3093, 3109, 512, 42, 10, 1, false⟩,
   ⟨3109, 3125, 512, 42, 10, 1, false⟩, ⟨3125, 3141, 512, 42, 10, 1, false⟩,
   ⟨3141, 3157, 512, 42, 10, 1, false⟩, ⟨3157, 3173, 512, 42, 10, 1, false⟩,
   ⟨3173, 3189, 512, 42, 10, 1, false⟩, ⟨3189, 3205, 512, 42, 10, 1, false⟩,
   ⟨3205, 3221, 512, 42, 10, 1, false⟩, ⟨3221, 3237, 512, 42, 10, 1, false⟩,
   ⟨3237, 3253, 512, 42, 10, 1, false⟩, ⟨3253, 3269, 512, 42, 10, 1, false⟩,
   ⟨3269, 3301, 512, 42, 14, 1, false⟩, ⟨3301, 3333, 512, 42, 12, 1, false⟩,
   ⟨3333, 3365, 512, 42, 12, 1, false⟩, ⟨3365, 3397, 512, 42, 12, 1, false⟩,
   ⟨3397, 3429, 512, 42, 11, 1, false⟩, ⟨3429, 3461, 512, 42, 11, 1, false⟩,
   ⟨3461, 3493, 512, 42, 11, 1, false⟩, ⟨3493, 3525, 512, 42, 11, 1, false⟩,
   ⟨3525, 3557, 512, 42, 10, 1, false⟩, ⟨3557, 3589, 512, 42, 10, 1, false⟩,
   ⟨3589, 3621, 512, 41, 10, 1, false⟩, ⟨3621, 3653, 512, 41, 10, 1, false⟩,
   ⟨3653, 3685, 512, 41, 10, 1, false⟩, ⟨3685, 3717, 512, 41, 10, 1, false⟩,
   ⟨3717, 3749, 512, 41, 9, 1, false⟩, ⟨3749, 3781, 512, 41, 9, 1, false⟩,
   ⟨3781, 3813, 512, 41, 9, 1, false⟩, ⟨3813, 3845, 512, 41, 9, 1, false⟩,
   ⟨3845, 3877, 512, 41, 9, 1, false⟩, ⟨3877, 3909, 512, 41, 9, 1, false⟩]
def pcp069_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨3909, 3941, 512, 41, 9, 1, false⟩, ⟨3941, 3973, 512, 41, 8, 1, false⟩,
   ⟨3973, 4005, 512, 41, 8, 1, false⟩, ⟨4005, 4037, 512, 41, 8, 1, false⟩,
   ⟨4037, 4069, 512, 41, 8, 1, false⟩, ⟨4069, 4101, 512, 41, 8, 1, false⟩,
   ⟨4101, 4133, 512, 40, 8, 1, false⟩, ⟨4133, 4165, 512, 40, 8, 1, false⟩,
   ⟨4165, 4197, 512, 40, 8, 1, false⟩, ⟨4197, 4261, 512, 40, 11, 1, false⟩,
   ⟨4261, 4325, 512, 40, 9, 1, false⟩, ⟨4325, 4389, 512, 40, 9, 1, false⟩,
   ⟨4389, 4453, 512, 40, 8, 1, false⟩, ⟨4453, 4517, 512, 40, 8, 1, false⟩,
   ⟨4517, 4581, 512, 40, 8, 1, false⟩, ⟨4581, 4645, 512, 40, 7, 1, false⟩,
   ⟨4645, 4709, 512, 39, 7, 1, false⟩, ⟨4709, 4773, 512, 39, 7, 1, false⟩,
   ⟨4773, 4837, 512, 39, 7, 1, false⟩, ⟨4837, 4901, 512, 39, 7, 1, false⟩,
   ⟨4901, 4965, 512, 39, 7, 1, false⟩, ⟨4965, 5029, 512, 39, 7, 1, false⟩,
   ⟨5029, 5093, 512, 39, 6, 1, false⟩, ⟨5093, 5157, 512, 39, 6, 1, false⟩,
   ⟨5157, 5221, 512, 38, 6, 1, false⟩, ⟨5221, 5285, 512, 38, 6, 1, false⟩,
   ⟨5285, 5413, 512, 38, 9, 1, false⟩, ⟨5413, 5541, 512, 38, 7, 1, false⟩,
   ⟨5541, 5669, 512, 38, 7, 1, false⟩, ⟨5669, 5797, 512, 37, 7, 1, false⟩,
   ⟨5797, 5925, 512, 37, 6, 1, false⟩, ⟨5925, 6053, 512, 37, 6, 1, false⟩,
   ⟨6053, 6181, 512, 37, 6, 1, false⟩, ⟨6181, 6309, 512, 36, 6, 1, false⟩,
   ⟨6309, 6437, 512, 36, 5, 1, false⟩, ⟨6437, 6565, 512, 36, 5, 1, false⟩,
   ⟨6565, 6693, 512, 36, 5, 1, false⟩, ⟨6693, 6821, 512, 35, 5, 1, false⟩,
   ⟨6821, 6949, 512, 35, 5, 1, false⟩, ⟨6949, 7077, 512, 35, 5, 1, false⟩,
   ⟨7077, 7333, 512, 35, 9, 1, false⟩, ⟨7333, 7589, 512, 34, 7, 1, false⟩,
   ⟨7589, 7845, 512, 34, 6, 1, false⟩, ⟨7845, 8101, 512, 33, 6, 1, false⟩,
   ⟨8101, 8357, 512, 33, 5, 1, false⟩, ⟨8357, 8613, 512, 32, 5, 1, false⟩,
   ⟨8613, 8869, 512, 32, 5, 1, false⟩, ⟨8869, 9125, 512, 31, 5, 1, false⟩,
   ⟨9125, 9381, 512, 31, 5, 1, false⟩, ⟨9381, 9637, 512, 30, 5, 1, false⟩,
   ⟨9637, 9893, 512, 30, 5, 1, false⟩, ⟨9893, 10149, 512, 29, 6, 0, false⟩,
   ⟨10149, 10405, 512, 29, 5, 0, false⟩, ⟨10405, 10661, 512, 28, 5, 0, false⟩,
   ⟨10661, 11173, 512, 28, 6, 1, false⟩, ⟨11173, 11685, 512, 27, 6, 1, false⟩,
   ⟨11685, 12197, 512, 26, 5, 1, false⟩, ⟨12197, 12709, 512, 25, 6, 0, false⟩,
   ⟨12709, 13221, 512, 24, 5, 0, false⟩, ⟨13221, 13733, 512, 23, 5, 0, false⟩]
def pcp069_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨13733, 14245, 512, 22, 5, 0, false⟩, ⟨14245, 14757, 512, 21, 5, 0, false⟩,
   ⟨14757, 15269, 512, 20, 4, 0, false⟩, ⟨15269, 15781, 512, 19, 4, 0, false⟩,
   ⟨15781, 16293, 512, 18, 4, 0, false⟩, ⟨16293, 16805, 512, 17, 4, 0, false⟩,
   ⟨16805, 17317, 512, 16, 4, 0, false⟩, ⟨17317, 18341, 512, 15, 6, 1, false⟩,
   ⟨18341, 19365, 512, 13, 6, 0, false⟩, ⟨19365, 20389, 512, 11, 5, 0, false⟩,
   ⟨20389, 21413, 512, 9, 5, 0, false⟩, ⟨21413, 22437, 512, 7, 5, 0, false⟩,
   ⟨22437, 23461, 512, 5, 4, 0, false⟩, ⟨23461, 24576, 512, 3, 3, 0, false⟩]
def pcp069_od3_s1_boxes : List OddFastBox :=
  pcp069_od3_s1_boxes_c0 ++ pcp069_od3_s1_boxes_c1 ++ pcp069_od3_s1_boxes_c2
private theorem pcp069_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 3 48 1 24576 512
      3909 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 3 48 1 24576 512
      2695 512 (pcp069_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_59 <|
  hr
private theorem pcp069_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 3 48 1 24576 512
      13733 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 3 48 1 24576 512
      3909 512 (pcp069_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_119 <|
  hr
private theorem pcp069_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 3 48 1 24576 512
      13733 512 pcp069_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od3_s1_133 <|
  checkOddSegFast_nil (by decide)
theorem pcp069_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 3 48 1 24576 512
      2695 512 pcp069_od3_s1_boxes = true :=
  pcp069_od3_s1_ok_s0 <|
  pcp069_od3_s1_ok_s1 <|
  pcp069_od3_s1_ok_last

theorem pcp069_od3_s1 :
    OnRect 2585 2592 6300 6345 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp069_alpha 48 1 3
        2695 512 24576 512) :=
  pcp069_oddSeg 3 2695 512 (by decide) 24576 512 (by decide)
    pcp069_od3_s1_boxes rfl pcp069_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
