/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP116Core

/-!
# Parent Odd Continuum Chunk 2 for `[509/1000,1021/2000]x[501/400,101/80]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp116_od2_s0_0 :
    pcp116_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_1 :
    pcp116_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_2 :
    pcp116_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_3 :
    pcp116_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_4 :
    pcp116_odBoxOk 2
      ⟨53, 54, 16, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_5 :
    pcp116_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_6 :
    pcp116_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_7 :
    pcp116_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_8 :
    pcp116_odBoxOk 2
      ⟨111, 112, 32, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_9 :
    pcp116_odBoxOk 2
      ⟨224, 225, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_10 :
    pcp116_odBoxOk 2
      ⟨450, 451, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_11 :
    pcp116_odBoxOk 2
      ⟨451, 452, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_12 :
    pcp116_odBoxOk 2
      ⟨452, 453, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_13 :
    pcp116_odBoxOk 2
      ⟨906, 907, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_14 :
    pcp116_odBoxOk 2
      ⟨907, 908, 256, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_15 :
    pcp116_odBoxOk 2
      ⟨908, 909, 256, 51, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_16 :
    pcp116_odBoxOk 2
      ⟨1818, 1819, 512, 51, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_17 :
    pcp116_odBoxOk 2
      ⟨3638, 3639, 1024, 51, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s0_18 :
    pcp116_odBoxOk 2
      ⟨3639, 3640, 1024, 51, 17, 2, false⟩ = true := by
  decide +kernel
def pcp116_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 15, 1, true⟩, ⟨108, 109, 32, 45, 12, 1, true⟩,
   ⟨109, 110, 32, 45, 12, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨111, 112, 32, 45, 14, 4, true⟩, ⟨224, 225, 64, 45, 15, 1, false⟩,
   ⟨450, 451, 128, 45, 14, 1, false⟩, ⟨451, 452, 128, 45, 14, 1, false⟩,
   ⟨452, 453, 128, 45, 15, 1, false⟩, ⟨906, 907, 256, 51, 15, 1, false⟩,
   ⟨907, 908, 256, 51, 16, 1, false⟩, ⟨908, 909, 256, 51, 16, 2, false⟩,
   ⟨1818, 1819, 512, 51, 16, 2, false⟩, ⟨3638, 3639, 1024, 51, 16, 2, false⟩,
   ⟨3639, 3640, 1024, 51, 17, 2, false⟩]
theorem pcp116_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 2 48 1 3640 1024 24 8 pcp116_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s0_18 <|
  checkOddSegFast_nil (by decide)

theorem pcp116_od2_s0 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 2
        24 8 3640 1024) :=
  pcp116_oddSeg 2 24 8 (by decide) 3640 1024 (by decide)
    pcp116_od2_s0_boxes rfl pcp116_od2_s0_ok

theorem pcp116_od2_s1_0 :
    pcp116_odBoxOk 2
      ⟨2508, 2509, 512, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_1 :
    pcp116_odBoxOk 2
      ⟨2509, 2511, 512, 50, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_2 :
    pcp116_odBoxOk 2
      ⟨2511, 2515, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_3 :
    pcp116_odBoxOk 2
      ⟨2515, 2523, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_4 :
    pcp116_odBoxOk 2
      ⟨2523, 2539, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_5 :
    pcp116_odBoxOk 2
      ⟨2539, 2555, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_6 :
    pcp116_odBoxOk 2
      ⟨2555, 2571, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_7 :
    pcp116_odBoxOk 2
      ⟨2571, 2603, 512, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_8 :
    pcp116_odBoxOk 2
      ⟨2603, 2635, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_9 :
    pcp116_odBoxOk 2
      ⟨2635, 2667, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_10 :
    pcp116_odBoxOk 2
      ⟨2667, 2699, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_11 :
    pcp116_odBoxOk 2
      ⟨2699, 2731, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_12 :
    pcp116_odBoxOk 2
      ⟨2731, 2763, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_13 :
    pcp116_odBoxOk 2
      ⟨2763, 2795, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_14 :
    pcp116_odBoxOk 2
      ⟨2795, 2827, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_15 :
    pcp116_odBoxOk 2
      ⟨2827, 2859, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_16 :
    pcp116_odBoxOk 2
      ⟨2859, 2923, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_17 :
    pcp116_odBoxOk 2
      ⟨2923, 2987, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_18 :
    pcp116_odBoxOk 2
      ⟨2987, 3051, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_19 :
    pcp116_odBoxOk 2
      ⟨3051, 3115, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_20 :
    pcp116_odBoxOk 2
      ⟨3115, 3179, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_21 :
    pcp116_odBoxOk 2
      ⟨3179, 3243, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_22 :
    pcp116_odBoxOk 2
      ⟨3243, 3307, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_23 :
    pcp116_odBoxOk 2
      ⟨3307, 3371, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_24 :
    pcp116_odBoxOk 2
      ⟨3371, 3435, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_25 :
    pcp116_odBoxOk 2
      ⟨3435, 3499, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_26 :
    pcp116_odBoxOk 2
      ⟨3499, 3563, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_27 :
    pcp116_odBoxOk 2
      ⟨3563, 3627, 512, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_28 :
    pcp116_odBoxOk 2
      ⟨3627, 3691, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_29 :
    pcp116_odBoxOk 2
      ⟨3691, 3755, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_30 :
    pcp116_odBoxOk 2
      ⟨3755, 3819, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_31 :
    pcp116_odBoxOk 2
      ⟨3819, 3883, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_32 :
    pcp116_odBoxOk 2
      ⟨3883, 3947, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_33 :
    pcp116_odBoxOk 2
      ⟨3947, 4011, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_34 :
    pcp116_odBoxOk 2
      ⟨4011, 4075, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_35 :
    pcp116_odBoxOk 2
      ⟨4075, 4139, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_36 :
    pcp116_odBoxOk 2
      ⟨4139, 4203, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_37 :
    pcp116_odBoxOk 2
      ⟨4203, 4267, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_38 :
    pcp116_odBoxOk 2
      ⟨4267, 4331, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_39 :
    pcp116_odBoxOk 2
      ⟨4331, 4395, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_40 :
    pcp116_odBoxOk 2
      ⟨4395, 4459, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_41 :
    pcp116_odBoxOk 2
      ⟨4459, 4523, 512, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_42 :
    pcp116_odBoxOk 2
      ⟨4523, 4651, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_43 :
    pcp116_odBoxOk 2
      ⟨4651, 4779, 512, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_44 :
    pcp116_odBoxOk 2
      ⟨4779, 4907, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_45 :
    pcp116_odBoxOk 2
      ⟨4907, 5035, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_46 :
    pcp116_odBoxOk 2
      ⟨5035, 5163, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_47 :
    pcp116_odBoxOk 2
      ⟨5163, 5291, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_48 :
    pcp116_odBoxOk 2
      ⟨5291, 5419, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_49 :
    pcp116_odBoxOk 2
      ⟨5419, 5547, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_50 :
    pcp116_odBoxOk 2
      ⟨5547, 5675, 512, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_51 :
    pcp116_odBoxOk 2
      ⟨5675, 5803, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_52 :
    pcp116_odBoxOk 2
      ⟨5803, 5931, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_53 :
    pcp116_odBoxOk 2
      ⟨5931, 6059, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_54 :
    pcp116_odBoxOk 2
      ⟨6059, 6187, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_55 :
    pcp116_odBoxOk 2
      ⟨6187, 6315, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_56 :
    pcp116_odBoxOk 2
      ⟨6315, 6443, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_57 :
    pcp116_odBoxOk 2
      ⟨6443, 6571, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_58 :
    pcp116_odBoxOk 2
      ⟨6571, 6827, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_59 :
    pcp116_odBoxOk 2
      ⟨6827, 7083, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_60 :
    pcp116_odBoxOk 2
      ⟨7083, 7339, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_61 :
    pcp116_odBoxOk 2
      ⟨7339, 7595, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_62 :
    pcp116_odBoxOk 2
      ⟨7595, 7851, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_63 :
    pcp116_odBoxOk 2
      ⟨7851, 8107, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_64 :
    pcp116_odBoxOk 2
      ⟨8107, 8363, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_65 :
    pcp116_odBoxOk 2
      ⟨8363, 8619, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_66 :
    pcp116_odBoxOk 2
      ⟨8619, 8875, 512, 32, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_67 :
    pcp116_odBoxOk 2
      ⟨8875, 9131, 512, 31, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_68 :
    pcp116_odBoxOk 2
      ⟨9131, 9643, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_69 :
    pcp116_odBoxOk 2
      ⟨9643, 10155, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_70 :
    pcp116_odBoxOk 2
      ⟨10155, 10667, 512, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_71 :
    pcp116_odBoxOk 2
      ⟨10667, 11179, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_72 :
    pcp116_odBoxOk 2
      ⟨11179, 11691, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_73 :
    pcp116_odBoxOk 2
      ⟨11691, 12203, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_74 :
    pcp116_odBoxOk 2
      ⟨12203, 12715, 512, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_75 :
    pcp116_odBoxOk 2
      ⟨12715, 13227, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_76 :
    pcp116_odBoxOk 2
      ⟨13227, 13739, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_77 :
    pcp116_odBoxOk 2
      ⟨13739, 14763, 512, 22, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_78 :
    pcp116_odBoxOk 2
      ⟨14763, 15787, 512, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_79 :
    pcp116_odBoxOk 2
      ⟨15787, 16811, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_80 :
    pcp116_odBoxOk 2
      ⟨16811, 17835, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_81 :
    pcp116_odBoxOk 2
      ⟨17835, 18859, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_82 :
    pcp116_odBoxOk 2
      ⟨18859, 19883, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_83 :
    pcp116_odBoxOk 2
      ⟨19883, 20907, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_84 :
    pcp116_odBoxOk 2
      ⟨20907, 21931, 512, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_85 :
    pcp116_odBoxOk 2
      ⟨21931, 22955, 512, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp116_od2_s1_86 :
    pcp116_odBoxOk 2
      ⟨22955, 24576, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp116_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨2508, 2509, 512, 50, 12, 1, false⟩, ⟨2509, 2511, 512, 50, 12, 1, false⟩,
   ⟨2511, 2515, 512, 44, 12, 1, false⟩, ⟨2515, 2523, 512, 44, 12, 1, false⟩,
   ⟨2523, 2539, 512, 44, 12, 1, false⟩, ⟨2539, 2555, 512, 44, 11, 1, false⟩,
   ⟨2555, 2571, 512, 44, 11, 1, false⟩, ⟨2571, 2603, 512, 43, 12, 1, false⟩,
   ⟨2603, 2635, 512, 43, 11, 1, false⟩, ⟨2635, 2667, 512, 43, 10, 1, false⟩,
   ⟨2667, 2699, 512, 43, 10, 1, false⟩, ⟨2699, 2731, 512, 43, 9, 1, false⟩,
   ⟨2731, 2763, 512, 43, 9, 1, false⟩, ⟨2763, 2795, 512, 43, 9, 1, false⟩,
   ⟨2795, 2827, 512, 43, 9, 1, false⟩, ⟨2827, 2859, 512, 43, 9, 1, false⟩,
   ⟨2859, 2923, 512, 43, 11, 1, false⟩, ⟨2923, 2987, 512, 43, 10, 1, false⟩,
   ⟨2987, 3051, 512, 43, 9, 1, false⟩, ⟨3051, 3115, 512, 43, 9, 1, false⟩,
   ⟨3115, 3179, 512, 42, 9, 1, false⟩, ⟨3179, 3243, 512, 42, 8, 1, false⟩,
   ⟨3243, 3307, 512, 42, 8, 1, false⟩, ⟨3307, 3371, 512, 42, 8, 1, false⟩,
   ⟨3371, 3435, 512, 42, 8, 1, false⟩, ⟨3435, 3499, 512, 42, 7, 1, false⟩,
   ⟨3499, 3563, 512, 42, 7, 1, false⟩, ⟨3563, 3627, 512, 42, 7, 1, false⟩,
   ⟨3627, 3691, 512, 41, 7, 1, false⟩, ⟨3691, 3755, 512, 41, 7, 1, false⟩,
   ⟨3755, 3819, 512, 41, 7, 1, false⟩, ⟨3819, 3883, 512, 41, 7, 1, false⟩,
   ⟨3883, 3947, 512, 41, 7, 1, false⟩, ⟨3947, 4011, 512, 41, 7, 1, false⟩,
   ⟨4011, 4075, 512, 41, 7, 1, false⟩, ⟨4075, 4139, 512, 41, 7, 1, false⟩,
   ⟨4139, 4203, 512, 40, 7, 1, false⟩, ⟨4203, 4267, 512, 40, 7, 1, false⟩,
   ⟨4267, 4331, 512, 40, 7, 1, false⟩, ⟨4331, 4395, 512, 40, 7, 1, false⟩,
   ⟨4395, 4459, 512, 40, 7, 1, false⟩, ⟨4459, 4523, 512, 40, 6, 1, false⟩,
   ⟨4523, 4651, 512, 40, 10, 1, false⟩, ⟨4651, 4779, 512, 39, 9, 1, false⟩,
   ⟨4779, 4907, 512, 39, 8, 1, false⟩, ⟨4907, 5035, 512, 39, 8, 1, false⟩,
   ⟨5035, 5163, 512, 39, 7, 1, false⟩, ⟨5163, 5291, 512, 38, 7, 1, false⟩,
   ⟨5291, 5419, 512, 38, 7, 1, false⟩, ⟨5419, 5547, 512, 38, 7, 1, false⟩,
   ⟨5547, 5675, 512, 38, 6, 1, false⟩, ⟨5675, 5803, 512, 37, 6, 1, false⟩,
   ⟨5803, 5931, 512, 37, 6, 1, false⟩, ⟨5931, 6059, 512, 37, 6, 1, false⟩,
   ⟨6059, 6187, 512, 37, 5, 1, false⟩, ⟨6187, 6315, 512, 36, 5, 1, false⟩,
   ⟨6315, 6443, 512, 36, 5, 1, false⟩, ⟨6443, 6571, 512, 36, 5, 1, false⟩,
   ⟨6571, 6827, 512, 36, 7, 1, false⟩, ⟨6827, 7083, 512, 35, 6, 1, false⟩]
def pcp116_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7083, 7339, 512, 35, 6, 1, false⟩, ⟨7339, 7595, 512, 34, 5, 1, false⟩,
   ⟨7595, 7851, 512, 34, 5, 1, false⟩, ⟨7851, 8107, 512, 33, 5, 1, false⟩,
   ⟨8107, 8363, 512, 33, 5, 1, false⟩, ⟨8363, 8619, 512, 32, 5, 1, false⟩,
   ⟨8619, 8875, 512, 32, 4, 1, false⟩, ⟨8875, 9131, 512, 31, 4, 1, false⟩,
   ⟨9131, 9643, 512, 31, 6, 1, false⟩, ⟨9643, 10155, 512, 30, 6, 1, false⟩,
   ⟨10155, 10667, 512, 29, 8, 0, false⟩, ⟨10667, 11179, 512, 28, 6, 0, false⟩,
   ⟨11179, 11691, 512, 27, 5, 0, false⟩, ⟨11691, 12203, 512, 26, 5, 0, false⟩,
   ⟨12203, 12715, 512, 25, 4, 0, false⟩, ⟨12715, 13227, 512, 24, 4, 0, false⟩,
   ⟨13227, 13739, 512, 23, 4, 0, false⟩, ⟨13739, 14763, 512, 22, 6, 1, false⟩,
   ⟨14763, 15787, 512, 20, 6, 0, false⟩, ⟨15787, 16811, 512, 18, 5, 0, false⟩,
   ⟨16811, 17835, 512, 16, 5, 0, false⟩, ⟨17835, 18859, 512, 14, 5, 0, false⟩,
   ⟨18859, 19883, 512, 12, 4, 0, false⟩, ⟨19883, 20907, 512, 10, 4, 0, false⟩,
   ⟨20907, 21931, 512, 8, 4, 0, false⟩, ⟨21931, 22955, 512, 6, 4, 0, false⟩,
   ⟨22955, 24576, 512, 4, 4, 0, false⟩]
def pcp116_od2_s1_boxes : List OddFastBox :=
  pcp116_od2_s1_boxes_c0 ++ pcp116_od2_s1_boxes_c1
private theorem pcp116_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 2 48 1 24576 512
      7083 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 2 48 1 24576 512
      2508 512 (pcp116_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_59 <|
  hr
private theorem pcp116_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 2 48 1 24576 512
      7083 512 pcp116_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp116_od2_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp116_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp116_pPos pcp116_pNeg pcp116_pPosCol pcp116_pNegCol
      1018 1021 2505 2525 2000 2 48 1 24576 512
      2508 512 pcp116_od2_s1_boxes = true :=
  pcp116_od2_s1_ok_s0 <|
  pcp116_od2_s1_ok_last

theorem pcp116_od2_s1 :
    OnRect 1018 1021 2505 2525 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp116_alpha 48 1 2
        2508 512 24576 512) :=
  pcp116_oddSeg 2 2508 512 (by decide) 24576 512 (by decide)
    pcp116_od2_s1_boxes rfl pcp116_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
