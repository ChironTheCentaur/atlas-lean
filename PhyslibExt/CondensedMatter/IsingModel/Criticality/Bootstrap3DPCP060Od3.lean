/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP060Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[137/100,2199/1600]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp060_od3_s0_0 :
    pcp060_odBoxOk 3
      ⟨128, 129, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_1 :
    pcp060_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_2 :
    pcp060_odBoxOk 3
      ⟨130, 131, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_3 :
    pcp060_odBoxOk 3
      ⟨262, 263, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_4 :
    pcp060_odBoxOk 3
      ⟨263, 264, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_5 :
    pcp060_odBoxOk 3
      ⟨264, 265, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_6 :
    pcp060_odBoxOk 3
      ⟨265, 266, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_7 :
    pcp060_odBoxOk 3
      ⟨266, 267, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_8 :
    pcp060_odBoxOk 3
      ⟨267, 268, 64, 44, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_9 :
    pcp060_odBoxOk 3
      ⟨268, 269, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_10 :
    pcp060_odBoxOk 3
      ⟨538, 539, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_11 :
    pcp060_odBoxOk 3
      ⟨539, 540, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_12 :
    pcp060_odBoxOk 3
      ⟨540, 541, 128, 44, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_13 :
    pcp060_odBoxOk 3
      ⟨2164, 2165, 512, 50, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp060_od3_s0_14 :
    pcp060_odBoxOk 3
      ⟨4330, 4331, 1024, 50, 19, 5, true⟩ = true := by
  decide +kernel
def pcp060_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 16, 1, true⟩, ⟨129, 130, 32, 44, 14, 4, true⟩,
   ⟨130, 131, 32, 44, 16, 4, true⟩, ⟨262, 263, 64, 44, 14, 1, true⟩,
   ⟨263, 264, 64, 44, 14, 1, true⟩, ⟨264, 265, 64, 44, 14, 1, true⟩,
   ⟨265, 266, 64, 44, 14, 1, true⟩, ⟨266, 267, 64, 44, 15, 1, true⟩,
   ⟨267, 268, 64, 44, 17, 1, true⟩, ⟨268, 269, 64, 44, 16, 4, true⟩,
   ⟨538, 539, 128, 44, 14, 4, true⟩, ⟨539, 540, 128, 44, 15, 4, true⟩,
   ⟨540, 541, 128, 44, 17, 5, true⟩, ⟨2164, 2165, 512, 50, 17, 5, true⟩,
   ⟨4330, 4331, 1024, 50, 19, 5, true⟩]
theorem pcp060_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 3 48 1 4331 1024 128 32 pcp060_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp060_od3_s0 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 3
        128 32 4331 1024) :=
  pcp060_oddSeg 3 128 32 (by decide) 4331 1024 (by decide)
    pcp060_od3_s0_boxes rfl pcp060_od3_s0_ok

theorem pcp060_od3_s1_0 :
    pcp060_odBoxOk 3
      ⟨5547, 5549, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_1 :
    pcp060_odBoxOk 3
      ⟨5549, 5553, 1024, 49, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_2 :
    pcp060_odBoxOk 3
      ⟨5553, 5561, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_3 :
    pcp060_odBoxOk 3
      ⟨5561, 5577, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_4 :
    pcp060_odBoxOk 3
      ⟨5577, 5593, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_5 :
    pcp060_odBoxOk 3
      ⟨5593, 5625, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_6 :
    pcp060_odBoxOk 3
      ⟨5625, 5657, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_7 :
    pcp060_odBoxOk 3
      ⟨5657, 5689, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_8 :
    pcp060_odBoxOk 3
      ⟨5689, 5721, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_9 :
    pcp060_odBoxOk 3
      ⟨5721, 5753, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_10 :
    pcp060_odBoxOk 3
      ⟨5753, 5785, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_11 :
    pcp060_odBoxOk 3
      ⟨5785, 5817, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_12 :
    pcp060_odBoxOk 3
      ⟨5817, 5881, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_13 :
    pcp060_odBoxOk 3
      ⟨5881, 5945, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_14 :
    pcp060_odBoxOk 3
      ⟨5945, 6009, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_15 :
    pcp060_odBoxOk 3
      ⟨6009, 6073, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_16 :
    pcp060_odBoxOk 3
      ⟨6073, 6137, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_17 :
    pcp060_odBoxOk 3
      ⟨6137, 6201, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_18 :
    pcp060_odBoxOk 3
      ⟨6201, 6265, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_19 :
    pcp060_odBoxOk 3
      ⟨6265, 6329, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_20 :
    pcp060_odBoxOk 3
      ⟨6329, 6393, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_21 :
    pcp060_odBoxOk 3
      ⟨6393, 6457, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_22 :
    pcp060_odBoxOk 3
      ⟨6457, 6521, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_23 :
    pcp060_odBoxOk 3
      ⟨6521, 6649, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_24 :
    pcp060_odBoxOk 3
      ⟨6649, 6777, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_25 :
    pcp060_odBoxOk 3
      ⟨6777, 6905, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_26 :
    pcp060_odBoxOk 3
      ⟨6905, 7033, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_27 :
    pcp060_odBoxOk 3
      ⟨7033, 7161, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_28 :
    pcp060_odBoxOk 3
      ⟨7161, 7289, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_29 :
    pcp060_odBoxOk 3
      ⟨7289, 7417, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_30 :
    pcp060_odBoxOk 3
      ⟨7417, 7545, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_31 :
    pcp060_odBoxOk 3
      ⟨7545, 7673, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_32 :
    pcp060_odBoxOk 3
      ⟨7673, 7801, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_33 :
    pcp060_odBoxOk 3
      ⟨7801, 7929, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_34 :
    pcp060_odBoxOk 3
      ⟨7929, 8057, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_35 :
    pcp060_odBoxOk 3
      ⟨8057, 8185, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_36 :
    pcp060_odBoxOk 3
      ⟨8185, 8313, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_37 :
    pcp060_odBoxOk 3
      ⟨8313, 8441, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_38 :
    pcp060_odBoxOk 3
      ⟨8441, 8569, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_39 :
    pcp060_odBoxOk 3
      ⟨8569, 8825, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_40 :
    pcp060_odBoxOk 3
      ⟨8825, 9081, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_41 :
    pcp060_odBoxOk 3
      ⟨9081, 9337, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_42 :
    pcp060_odBoxOk 3
      ⟨9337, 9593, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_43 :
    pcp060_odBoxOk 3
      ⟨9593, 9849, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_44 :
    pcp060_odBoxOk 3
      ⟨9849, 10105, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_45 :
    pcp060_odBoxOk 3
      ⟨10105, 10361, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_46 :
    pcp060_odBoxOk 3
      ⟨10361, 10617, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_47 :
    pcp060_odBoxOk 3
      ⟨10617, 10873, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_48 :
    pcp060_odBoxOk 3
      ⟨10873, 11129, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_49 :
    pcp060_odBoxOk 3
      ⟨11129, 11385, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_50 :
    pcp060_odBoxOk 3
      ⟨11385, 11641, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_51 :
    pcp060_odBoxOk 3
      ⟨11641, 11897, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_52 :
    pcp060_odBoxOk 3
      ⟨11897, 12153, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_53 :
    pcp060_odBoxOk 3
      ⟨12153, 12409, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_54 :
    pcp060_odBoxOk 3
      ⟨12409, 12665, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_55 :
    pcp060_odBoxOk 3
      ⟨12665, 12921, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_56 :
    pcp060_odBoxOk 3
      ⟨12921, 13177, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_57 :
    pcp060_odBoxOk 3
      ⟨13177, 13433, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_58 :
    pcp060_odBoxOk 3
      ⟨13433, 13945, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_59 :
    pcp060_odBoxOk 3
      ⟨13945, 14457, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_60 :
    pcp060_odBoxOk 3
      ⟨14457, 14969, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_61 :
    pcp060_odBoxOk 3
      ⟨14969, 15481, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_62 :
    pcp060_odBoxOk 3
      ⟨15481, 15993, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_63 :
    pcp060_odBoxOk 3
      ⟨15993, 16505, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_64 :
    pcp060_odBoxOk 3
      ⟨16505, 17017, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_65 :
    pcp060_odBoxOk 3
      ⟨17017, 17529, 1024, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_66 :
    pcp060_odBoxOk 3
      ⟨17529, 18041, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_67 :
    pcp060_odBoxOk 3
      ⟨18041, 18553, 1024, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_68 :
    pcp060_odBoxOk 3
      ⟨18553, 19065, 1024, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_69 :
    pcp060_odBoxOk 3
      ⟨19065, 20089, 1024, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_70 :
    pcp060_odBoxOk 3
      ⟨20089, 21113, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_71 :
    pcp060_odBoxOk 3
      ⟨21113, 22137, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_72 :
    pcp060_odBoxOk 3
      ⟨22137, 23161, 1024, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_73 :
    pcp060_odBoxOk 3
      ⟨23161, 24185, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_74 :
    pcp060_odBoxOk 3
      ⟨24185, 25209, 1024, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_75 :
    pcp060_odBoxOk 3
      ⟨25209, 26233, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_76 :
    pcp060_odBoxOk 3
      ⟨26233, 27257, 1024, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_77 :
    pcp060_odBoxOk 3
      ⟨27257, 28281, 1024, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_78 :
    pcp060_odBoxOk 3
      ⟨28281, 30329, 1024, 21, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_79 :
    pcp060_odBoxOk 3
      ⟨30329, 32377, 1024, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_80 :
    pcp060_odBoxOk 3
      ⟨32377, 34425, 1024, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_81 :
    pcp060_odBoxOk 3
      ⟨34425, 36473, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_82 :
    pcp060_odBoxOk 3
      ⟨36473, 38521, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_83 :
    pcp060_odBoxOk 3
      ⟨38521, 40569, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_84 :
    pcp060_odBoxOk 3
      ⟨40569, 42617, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_85 :
    pcp060_odBoxOk 3
      ⟨42617, 44665, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_86 :
    pcp060_odBoxOk 3
      ⟨44665, 46713, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp060_od3_s1_87 :
    pcp060_odBoxOk 3
      ⟨46713, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp060_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨5547, 5549, 1024, 49, 13, 1, false⟩, ⟨5549, 5553, 1024, 49, 13, 1, false⟩,
   ⟨5553, 5561, 1024, 43, 13, 1, false⟩, ⟨5561, 5577, 1024, 43, 13, 1, false⟩,
   ⟨5577, 5593, 1024, 43, 12, 1, false⟩, ⟨5593, 5625, 1024, 43, 15, 1, false⟩,
   ⟨5625, 5657, 1024, 43, 12, 1, false⟩, ⟨5657, 5689, 1024, 43, 12, 1, false⟩,
   ⟨5689, 5721, 1024, 43, 11, 1, false⟩, ⟨5721, 5753, 1024, 43, 11, 1, false⟩,
   ⟨5753, 5785, 1024, 43, 11, 1, false⟩, ⟨5785, 5817, 1024, 43, 10, 1, false⟩,
   ⟨5817, 5881, 1024, 43, 13, 1, false⟩, ⟨5881, 5945, 1024, 43, 11, 1, false⟩,
   ⟨5945, 6009, 1024, 43, 11, 1, false⟩, ⟨6009, 6073, 1024, 43, 10, 1, false⟩,
   ⟨6073, 6137, 1024, 43, 10, 1, false⟩, ⟨6137, 6201, 1024, 43, 10, 1, false⟩,
   ⟨6201, 6265, 1024, 42, 9, 1, false⟩, ⟨6265, 6329, 1024, 42, 9, 1, false⟩,
   ⟨6329, 6393, 1024, 42, 9, 1, false⟩, ⟨6393, 6457, 1024, 42, 9, 1, false⟩,
   ⟨6457, 6521, 1024, 42, 8, 1, false⟩, ⟨6521, 6649, 1024, 42, 11, 1, false⟩,
   ⟨6649, 6777, 1024, 42, 10, 1, false⟩, ⟨6777, 6905, 1024, 42, 9, 1, false⟩,
   ⟨6905, 7033, 1024, 42, 9, 1, false⟩, ⟨7033, 7161, 1024, 42, 8, 1, false⟩,
   ⟨7161, 7289, 1024, 42, 8, 1, false⟩, ⟨7289, 7417, 1024, 41, 8, 1, false⟩,
   ⟨7417, 7545, 1024, 41, 8, 1, false⟩, ⟨7545, 7673, 1024, 41, 8, 1, false⟩,
   ⟨7673, 7801, 1024, 41, 8, 1, false⟩, ⟨7801, 7929, 1024, 41, 7, 1, false⟩,
   ⟨7929, 8057, 1024, 41, 7, 1, false⟩, ⟨8057, 8185, 1024, 41, 7, 1, false⟩,
   ⟨8185, 8313, 1024, 41, 7, 1, false⟩, ⟨8313, 8441, 1024, 40, 7, 1, false⟩,
   ⟨8441, 8569, 1024, 40, 7, 1, false⟩, ⟨8569, 8825, 1024, 40, 10, 1, false⟩,
   ⟨8825, 9081, 1024, 40, 8, 1, false⟩, ⟨9081, 9337, 1024, 40, 8, 1, false⟩,
   ⟨9337, 9593, 1024, 39, 8, 1, false⟩, ⟨9593, 9849, 1024, 39, 8, 1, false⟩,
   ⟨9849, 10105, 1024, 39, 7, 1, false⟩, ⟨10105, 10361, 1024, 39, 7, 1, false⟩,
   ⟨10361, 10617, 1024, 38, 7, 1, false⟩, ⟨10617, 10873, 1024, 38, 7, 1, false⟩,
   ⟨10873, 11129, 1024, 38, 6, 1, false⟩, ⟨11129, 11385, 1024, 38, 6, 1, false⟩,
   ⟨11385, 11641, 1024, 37, 6, 1, false⟩, ⟨11641, 11897, 1024, 37, 6, 1, false⟩,
   ⟨11897, 12153, 1024, 37, 6, 1, false⟩, ⟨12153, 12409, 1024, 37, 6, 1, false⟩,
   ⟨12409, 12665, 1024, 36, 6, 1, false⟩, ⟨12665, 12921, 1024, 36, 6, 1, false⟩,
   ⟨12921, 13177, 1024, 36, 6, 1, false⟩, ⟨13177, 13433, 1024, 36, 5, 1, false⟩,
   ⟨13433, 13945, 1024, 35, 8, 1, false⟩, ⟨13945, 14457, 1024, 35, 7, 1, false⟩]
def pcp060_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨14457, 14969, 1024, 34, 6, 1, false⟩, ⟨14969, 15481, 1024, 34, 6, 1, false⟩,
   ⟨15481, 15993, 1024, 33, 6, 1, false⟩, ⟨15993, 16505, 1024, 33, 6, 1, false⟩,
   ⟨16505, 17017, 1024, 32, 5, 1, false⟩, ⟨17017, 17529, 1024, 32, 7, 0, false⟩,
   ⟨17529, 18041, 1024, 31, 6, 0, false⟩, ⟨18041, 18553, 1024, 31, 6, 0, false⟩,
   ⟨18553, 19065, 1024, 30, 5, 0, false⟩, ⟨19065, 20089, 1024, 30, 7, 1, false⟩,
   ⟨20089, 21113, 1024, 29, 7, 0, false⟩, ⟨21113, 22137, 1024, 28, 6, 0, false⟩,
   ⟨22137, 23161, 1024, 27, 6, 0, false⟩, ⟨23161, 24185, 1024, 26, 5, 0, false⟩,
   ⟨24185, 25209, 1024, 25, 5, 0, false⟩, ⟨25209, 26233, 1024, 24, 5, 0, false⟩,
   ⟨26233, 27257, 1024, 23, 4, 0, false⟩, ⟨27257, 28281, 1024, 22, 4, 0, false⟩,
   ⟨28281, 30329, 1024, 21, 9, 0, false⟩, ⟨30329, 32377, 1024, 19, 6, 0, false⟩,
   ⟨32377, 34425, 1024, 17, 6, 0, false⟩, ⟨34425, 36473, 1024, 15, 5, 0, false⟩,
   ⟨36473, 38521, 1024, 13, 5, 0, false⟩, ⟨38521, 40569, 1024, 11, 5, 0, false⟩,
   ⟨40569, 42617, 1024, 9, 4, 0, false⟩, ⟨42617, 44665, 1024, 7, 4, 0, false⟩,
   ⟨44665, 46713, 1024, 5, 4, 0, false⟩, ⟨46713, 49152, 1024, 3, 3, 0, false⟩]
def pcp060_od3_s1_boxes : List OddFastBox :=
  pcp060_od3_s1_boxes_c0 ++ pcp060_od3_s1_boxes_c1
private theorem pcp060_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 3 48 1 49152 1024
      14457 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 3 48 1 49152 1024
      5547 1024 (pcp060_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_59 <|
  hr
private theorem pcp060_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 3 48 1 49152 1024
      14457 1024 pcp060_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp060_od3_s1_87 <|
  checkOddSegFast_nil (by decide)
theorem pcp060_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp060_pPos pcp060_pNeg pcp060_pPosCol pcp060_pNegCol
      20680 20736 54800 54975 40000 3 48 1 49152 1024
      5547 1024 pcp060_od3_s1_boxes = true :=
  pcp060_od3_s1_ok_s0 <|
  pcp060_od3_s1_ok_last

theorem pcp060_od3_s1 :
    OnRect 20680 20736 54800 54975 40000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp060_alpha 48 1 3
        5547 1024 49152 1024) :=
  pcp060_oddSeg 3 5547 1024 (by decide) 49152 1024 (by decide)
    pcp060_od3_s1_boxes rfl pcp060_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
