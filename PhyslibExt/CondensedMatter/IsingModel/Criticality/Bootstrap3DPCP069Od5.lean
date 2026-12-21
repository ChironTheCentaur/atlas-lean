/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP069Core

/-!
# Parent Odd Continuum Chunk 5 for `[517/1000,324/625]x[63/50,1269/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp069_od5_s0_0 :
    pcp069_odBoxOk 5
      ⟨96, 97, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_1 :
    pcp069_odBoxOk 5
      ⟨97, 98, 16, 42, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_2 :
    pcp069_odBoxOk 5
      ⟨98, 99, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_3 :
    pcp069_odBoxOk 5
      ⟨99, 100, 16, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_4 :
    pcp069_odBoxOk 5
      ⟨200, 201, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_5 :
    pcp069_odBoxOk 5
      ⟨201, 202, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_6 :
    pcp069_odBoxOk 5
      ⟨202, 203, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_7 :
    pcp069_odBoxOk 5
      ⟨406, 407, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_8 :
    pcp069_odBoxOk 5
      ⟨814, 815, 128, 42, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_9 :
    pcp069_odBoxOk 5
      ⟨3260, 3261, 512, 48, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp069_od5_s0_10 :
    pcp069_odBoxOk 5
      ⟨6522, 6523, 1024, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp069_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 9, 1, true⟩, ⟨97, 98, 16, 42, 9, 1, true⟩, ⟨98, 99, 16, 42, 10, 1, true⟩,
   ⟨99, 100, 16, 42, 11, 1, true⟩, ⟨200, 201, 32, 42, 10, 1, true⟩,
   ⟨201, 202, 32, 42, 11, 1, true⟩, ⟨202, 203, 32, 42, 13, 1, true⟩,
   ⟨406, 407, 64, 42, 13, 1, true⟩, ⟨814, 815, 128, 42, 13, 4, true⟩,
   ⟨3260, 3261, 512, 48, 14, 4, true⟩, ⟨6522, 6523, 1024, 48, 16, 5, true⟩]
theorem pcp069_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 5 48 1 6523 1024 96 16 pcp069_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp069_od5_s0 :
    OnRect 2585 2592 6300 6345 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp069_alpha 48 1 5
        96 16 6523 1024) :=
  pcp069_oddSeg 5 96 16 (by decide) 6523 1024 (by decide)
    pcp069_od5_s0_boxes rfl pcp069_od5_s0_ok

theorem pcp069_od5_s1_0 :
    pcp069_odBoxOk 5
      ⟨6811, 6813, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_1 :
    pcp069_odBoxOk 5
      ⟨6813, 6817, 1024, 48, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_2 :
    pcp069_odBoxOk 5
      ⟨6817, 6825, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_3 :
    pcp069_odBoxOk 5
      ⟨6825, 6841, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_4 :
    pcp069_odBoxOk 5
      ⟨6841, 6857, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_5 :
    pcp069_odBoxOk 5
      ⟨6857, 6873, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_6 :
    pcp069_odBoxOk 5
      ⟨6873, 6905, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_7 :
    pcp069_odBoxOk 5
      ⟨6905, 6937, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_8 :
    pcp069_odBoxOk 5
      ⟨6937, 6969, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_9 :
    pcp069_odBoxOk 5
      ⟨6969, 7001, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_10 :
    pcp069_odBoxOk 5
      ⟨7001, 7033, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_11 :
    pcp069_odBoxOk 5
      ⟨7033, 7065, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_12 :
    pcp069_odBoxOk 5
      ⟨7065, 7097, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_13 :
    pcp069_odBoxOk 5
      ⟨7097, 7129, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_14 :
    pcp069_odBoxOk 5
      ⟨7129, 7161, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_15 :
    pcp069_odBoxOk 5
      ⟨7161, 7193, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_16 :
    pcp069_odBoxOk 5
      ⟨7193, 7225, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_17 :
    pcp069_odBoxOk 5
      ⟨7225, 7257, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_18 :
    pcp069_odBoxOk 5
      ⟨7257, 7289, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_19 :
    pcp069_odBoxOk 5
      ⟨7289, 7321, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_20 :
    pcp069_odBoxOk 5
      ⟨7321, 7385, 1024, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_21 :
    pcp069_odBoxOk 5
      ⟨7385, 7449, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_22 :
    pcp069_odBoxOk 5
      ⟨7449, 7513, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_23 :
    pcp069_odBoxOk 5
      ⟨7513, 7577, 1024, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_24 :
    pcp069_odBoxOk 5
      ⟨7577, 7641, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_25 :
    pcp069_odBoxOk 5
      ⟨7641, 7673, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_26 :
    pcp069_odBoxOk 5
      ⟨7673, 7705, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_27 :
    pcp069_odBoxOk 5
      ⟨7705, 7737, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_28 :
    pcp069_odBoxOk 5
      ⟨7737, 7769, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_29 :
    pcp069_odBoxOk 5
      ⟨7769, 7801, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_30 :
    pcp069_odBoxOk 5
      ⟨7801, 7833, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_31 :
    pcp069_odBoxOk 5
      ⟨7833, 7865, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_32 :
    pcp069_odBoxOk 5
      ⟨7865, 7897, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_33 :
    pcp069_odBoxOk 5
      ⟨7897, 7929, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_34 :
    pcp069_odBoxOk 5
      ⟨7929, 7961, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_35 :
    pcp069_odBoxOk 5
      ⟨7961, 7993, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_36 :
    pcp069_odBoxOk 5
      ⟨7993, 8025, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_37 :
    pcp069_odBoxOk 5
      ⟨8025, 8057, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_38 :
    pcp069_odBoxOk 5
      ⟨8057, 8089, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_39 :
    pcp069_odBoxOk 5
      ⟨8089, 8121, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_40 :
    pcp069_odBoxOk 5
      ⟨8121, 8153, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_41 :
    pcp069_odBoxOk 5
      ⟨8153, 8185, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_42 :
    pcp069_odBoxOk 5
      ⟨8185, 8217, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_43 :
    pcp069_odBoxOk 5
      ⟨8217, 8249, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_44 :
    pcp069_odBoxOk 5
      ⟨8249, 8281, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_45 :
    pcp069_odBoxOk 5
      ⟨8281, 8313, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_46 :
    pcp069_odBoxOk 5
      ⟨8313, 8345, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_47 :
    pcp069_odBoxOk 5
      ⟨8345, 8377, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_48 :
    pcp069_odBoxOk 5
      ⟨8377, 8409, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_49 :
    pcp069_odBoxOk 5
      ⟨8409, 8441, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_50 :
    pcp069_odBoxOk 5
      ⟨8441, 8473, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_51 :
    pcp069_odBoxOk 5
      ⟨8473, 8505, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_52 :
    pcp069_odBoxOk 5
      ⟨8505, 8537, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_53 :
    pcp069_odBoxOk 5
      ⟨8537, 8569, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_54 :
    pcp069_odBoxOk 5
      ⟨8569, 8633, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_55 :
    pcp069_odBoxOk 5
      ⟨8633, 8697, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_56 :
    pcp069_odBoxOk 5
      ⟨8697, 8761, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_57 :
    pcp069_odBoxOk 5
      ⟨8761, 8825, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_58 :
    pcp069_odBoxOk 5
      ⟨8825, 8889, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_59 :
    pcp069_odBoxOk 5
      ⟨8889, 8953, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_60 :
    pcp069_odBoxOk 5
      ⟨8953, 9017, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_61 :
    pcp069_odBoxOk 5
      ⟨9017, 9081, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_62 :
    pcp069_odBoxOk 5
      ⟨9081, 9145, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_63 :
    pcp069_odBoxOk 5
      ⟨9145, 9209, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_64 :
    pcp069_odBoxOk 5
      ⟨9209, 9273, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_65 :
    pcp069_odBoxOk 5
      ⟨9273, 9337, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_66 :
    pcp069_odBoxOk 5
      ⟨9337, 9401, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_67 :
    pcp069_odBoxOk 5
      ⟨9401, 9465, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_68 :
    pcp069_odBoxOk 5
      ⟨9465, 9593, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_69 :
    pcp069_odBoxOk 5
      ⟨9593, 9721, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_70 :
    pcp069_odBoxOk 5
      ⟨9721, 9849, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_71 :
    pcp069_odBoxOk 5
      ⟨9849, 9977, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_72 :
    pcp069_odBoxOk 5
      ⟨9977, 10105, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_73 :
    pcp069_odBoxOk 5
      ⟨10105, 10233, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_74 :
    pcp069_odBoxOk 5
      ⟨10233, 10361, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_75 :
    pcp069_odBoxOk 5
      ⟨10361, 10489, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_76 :
    pcp069_odBoxOk 5
      ⟨10489, 10617, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_77 :
    pcp069_odBoxOk 5
      ⟨10617, 10745, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_78 :
    pcp069_odBoxOk 5
      ⟨10745, 10873, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_79 :
    pcp069_odBoxOk 5
      ⟨10873, 11001, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_80 :
    pcp069_odBoxOk 5
      ⟨11001, 11129, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_81 :
    pcp069_odBoxOk 5
      ⟨11129, 11385, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_82 :
    pcp069_odBoxOk 5
      ⟨11385, 11641, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_83 :
    pcp069_odBoxOk 5
      ⟨11641, 11897, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_84 :
    pcp069_odBoxOk 5
      ⟨11897, 12153, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_85 :
    pcp069_odBoxOk 5
      ⟨12153, 12409, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_86 :
    pcp069_odBoxOk 5
      ⟨12409, 12665, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_87 :
    pcp069_odBoxOk 5
      ⟨12665, 12921, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_88 :
    pcp069_odBoxOk 5
      ⟨12921, 13177, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_89 :
    pcp069_odBoxOk 5
      ⟨13177, 13433, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_90 :
    pcp069_odBoxOk 5
      ⟨13433, 13689, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_91 :
    pcp069_odBoxOk 5
      ⟨13689, 13945, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_92 :
    pcp069_odBoxOk 5
      ⟨13945, 14201, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_93 :
    pcp069_odBoxOk 5
      ⟨14201, 14457, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_94 :
    pcp069_odBoxOk 5
      ⟨14457, 14713, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_95 :
    pcp069_odBoxOk 5
      ⟨14713, 15225, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_96 :
    pcp069_odBoxOk 5
      ⟨15225, 15737, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_97 :
    pcp069_odBoxOk 5
      ⟨15737, 16249, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_98 :
    pcp069_odBoxOk 5
      ⟨16249, 16761, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_99 :
    pcp069_odBoxOk 5
      ⟨16761, 17273, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_100 :
    pcp069_odBoxOk 5
      ⟨17273, 17785, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_101 :
    pcp069_odBoxOk 5
      ⟨17785, 18297, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_102 :
    pcp069_odBoxOk 5
      ⟨18297, 18809, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_103 :
    pcp069_odBoxOk 5
      ⟨18809, 19321, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_104 :
    pcp069_odBoxOk 5
      ⟨19321, 19833, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_105 :
    pcp069_odBoxOk 5
      ⟨19833, 20345, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_106 :
    pcp069_odBoxOk 5
      ⟨20345, 20857, 1024, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_107 :
    pcp069_odBoxOk 5
      ⟨20857, 21369, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_108 :
    pcp069_odBoxOk 5
      ⟨21369, 22393, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_109 :
    pcp069_odBoxOk 5
      ⟨22393, 23417, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_110 :
    pcp069_odBoxOk 5
      ⟨23417, 24441, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_111 :
    pcp069_odBoxOk 5
      ⟨24441, 25465, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_112 :
    pcp069_odBoxOk 5
      ⟨25465, 26489, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_113 :
    pcp069_odBoxOk 5
      ⟨26489, 27513, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_114 :
    pcp069_odBoxOk 5
      ⟨27513, 28537, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_115 :
    pcp069_odBoxOk 5
      ⟨28537, 29561, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_116 :
    pcp069_odBoxOk 5
      ⟨29561, 30585, 1024, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_117 :
    pcp069_odBoxOk 5
      ⟨30585, 31609, 1024, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_118 :
    pcp069_odBoxOk 5
      ⟨31609, 32633, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_119 :
    pcp069_odBoxOk 5
      ⟨32633, 33657, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_120 :
    pcp069_odBoxOk 5
      ⟨33657, 34681, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_121 :
    pcp069_odBoxOk 5
      ⟨34681, 36729, 1024, 15, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_122 :
    pcp069_odBoxOk 5
      ⟨36729, 38777, 1024, 13, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_123 :
    pcp069_odBoxOk 5
      ⟨38777, 40825, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_124 :
    pcp069_odBoxOk 5
      ⟨40825, 42873, 1024, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_125 :
    pcp069_odBoxOk 5
      ⟨42873, 44921, 1024, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_126 :
    pcp069_odBoxOk 5
      ⟨44921, 46969, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp069_od5_s1_127 :
    pcp069_odBoxOk 5
      ⟨46969, 49152, 1024, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp069_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨6811, 6813, 1024, 48, 15, 1, false⟩, ⟨6813, 6817, 1024, 48, 14, 1, false⟩,
   ⟨6817, 6825, 1024, 42, 13, 1, false⟩, ⟨6825, 6841, 1024, 42, 13, 1, false⟩,
   ⟨6841, 6857, 1024, 42, 12, 1, false⟩, ⟨6857, 6873, 1024, 42, 12, 1, false⟩,
   ⟨6873, 6905, 1024, 42, 14, 1, false⟩, ⟨6905, 6937, 1024, 42, 12, 1, false⟩,
   ⟨6937, 6969, 1024, 42, 11, 1, false⟩, ⟨6969, 7001, 1024, 42, 11, 1, false⟩,
   ⟨7001, 7033, 1024, 42, 10, 1, false⟩, ⟨7033, 7065, 1024, 42, 10, 1, false⟩,
   ⟨7065, 7097, 1024, 42, 10, 1, false⟩, ⟨7097, 7129, 1024, 42, 10, 1, false⟩,
   ⟨7129, 7161, 1024, 42, 10, 1, false⟩, ⟨7161, 7193, 1024, 42, 10, 1, false⟩,
   ⟨7193, 7225, 1024, 41, 10, 1, false⟩, ⟨7225, 7257, 1024, 41, 10, 1, false⟩,
   ⟨7257, 7289, 1024, 41, 10, 1, false⟩, ⟨7289, 7321, 1024, 41, 9, 1, false⟩,
   ⟨7321, 7385, 1024, 41, 14, 1, false⟩, ⟨7385, 7449, 1024, 41, 12, 1, false⟩,
   ⟨7449, 7513, 1024, 41, 12, 1, false⟩, ⟨7513, 7577, 1024, 41, 12, 1, false⟩,
   ⟨7577, 7641, 1024, 41, 13, 1, false⟩, ⟨7641, 7673, 1024, 41, 9, 1, false⟩,
   ⟨7673, 7705, 1024, 41, 9, 1, false⟩, ⟨7705, 7737, 1024, 41, 9, 1, false⟩,
   ⟨7737, 7769, 1024, 41, 9, 1, false⟩, ⟨7769, 7801, 1024, 41, 9, 1, false⟩,
   ⟨7801, 7833, 1024, 41, 9, 1, false⟩, ⟨7833, 7865, 1024, 41, 9, 1, false⟩,
   ⟨7865, 7897, 1024, 41, 10, 1, false⟩, ⟨7897, 7929, 1024, 41, 10, 1, false⟩,
   ⟨7929, 7961, 1024, 41, 10, 1, false⟩, ⟨7961, 7993, 1024, 41, 10, 1, false⟩,
   ⟨7993, 8025, 1024, 41, 10, 1, false⟩, ⟨8025, 8057, 1024, 41, 10, 1, false⟩,
   ⟨8057, 8089, 1024, 41, 10, 1, false⟩, ⟨8089, 8121, 1024, 41, 10, 1, false⟩,
   ⟨8121, 8153, 1024, 41, 10, 1, false⟩, ⟨8153, 8185, 1024, 41, 10, 1, false⟩,
   ⟨8185, 8217, 1024, 41, 10, 1, false⟩, ⟨8217, 8249, 1024, 40, 10, 1, false⟩,
   ⟨8249, 8281, 1024, 40, 10, 1, false⟩, ⟨8281, 8313, 1024, 40, 10, 1, false⟩,
   ⟨8313, 8345, 1024, 40, 10, 1, false⟩, ⟨8345, 8377, 1024, 40, 10, 1, false⟩,
   ⟨8377, 8409, 1024, 40, 9, 1, false⟩, ⟨8409, 8441, 1024, 40, 9, 1, false⟩,
   ⟨8441, 8473, 1024, 40, 9, 1, false⟩, ⟨8473, 8505, 1024, 40, 9, 1, false⟩,
   ⟨8505, 8537, 1024, 40, 9, 1, false⟩, ⟨8537, 8569, 1024, 40, 9, 1, false⟩,
   ⟨8569, 8633, 1024, 40, 12, 1, false⟩, ⟨8633, 8697, 1024, 40, 10, 1, false⟩,
   ⟨8697, 8761, 1024, 40, 10, 1, false⟩, ⟨8761, 8825, 1024, 40, 9, 1, false⟩,
   ⟨8825, 8889, 1024, 40, 9, 1, false⟩, ⟨8889, 8953, 1024, 40, 9, 1, false⟩]
def pcp069_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨8953, 9017, 1024, 40, 9, 1, false⟩, ⟨9017, 9081, 1024, 40, 8, 1, false⟩,
   ⟨9081, 9145, 1024, 40, 8, 1, false⟩, ⟨9145, 9209, 1024, 40, 8, 1, false⟩,
   ⟨9209, 9273, 1024, 40, 8, 1, false⟩, ⟨9273, 9337, 1024, 39, 8, 1, false⟩,
   ⟨9337, 9401, 1024, 39, 7, 1, false⟩, ⟨9401, 9465, 1024, 39, 7, 1, false⟩,
   ⟨9465, 9593, 1024, 39, 10, 1, false⟩, ⟨9593, 9721, 1024, 39, 9, 1, false⟩,
   ⟨9721, 9849, 1024, 39, 8, 1, false⟩, ⟨9849, 9977, 1024, 39, 8, 1, false⟩,
   ⟨9977, 10105, 1024, 39, 7, 1, false⟩, ⟨10105, 10233, 1024, 39, 7, 1, false⟩,
   ⟨10233, 10361, 1024, 39, 7, 1, false⟩, ⟨10361, 10489, 1024, 38, 7, 1, false⟩,
   ⟨10489, 10617, 1024, 38, 7, 1, false⟩, ⟨10617, 10745, 1024, 38, 7, 1, false⟩,
   ⟨10745, 10873, 1024, 38, 6, 1, false⟩, ⟨10873, 11001, 1024, 38, 6, 1, false⟩,
   ⟨11001, 11129, 1024, 38, 6, 1, false⟩, ⟨11129, 11385, 1024, 38, 9, 1, false⟩,
   ⟨11385, 11641, 1024, 37, 7, 1, false⟩, ⟨11641, 11897, 1024, 37, 7, 1, false⟩,
   ⟨11897, 12153, 1024, 37, 7, 1, false⟩, ⟨12153, 12409, 1024, 37, 6, 1, false⟩,
   ⟨12409, 12665, 1024, 36, 6, 1, false⟩, ⟨12665, 12921, 1024, 36, 6, 1, false⟩,
   ⟨12921, 13177, 1024, 36, 5, 1, false⟩, ⟨13177, 13433, 1024, 36, 5, 1, false⟩,
   ⟨13433, 13689, 1024, 35, 5, 1, false⟩, ⟨13689, 13945, 1024, 35, 5, 1, false⟩,
   ⟨13945, 14201, 1024, 35, 5, 1, false⟩, ⟨14201, 14457, 1024, 35, 5, 1, false⟩,
   ⟨14457, 14713, 1024, 34, 5, 1, false⟩, ⟨14713, 15225, 1024, 34, 7, 1, false⟩,
   ⟨15225, 15737, 1024, 34, 6, 1, false⟩, ⟨15737, 16249, 1024, 33, 6, 1, false⟩,
   ⟨16249, 16761, 1024, 33, 5, 1, false⟩, ⟨16761, 17273, 1024, 32, 5, 1, false⟩,
   ⟨17273, 17785, 1024, 32, 5, 1, false⟩, ⟨17785, 18297, 1024, 31, 5, 1, false⟩,
   ⟨18297, 18809, 1024, 31, 5, 1, false⟩, ⟨18809, 19321, 1024, 30, 5, 1, false⟩,
   ⟨19321, 19833, 1024, 30, 5, 1, false⟩, ⟨19833, 20345, 1024, 29, 7, 0, false⟩,
   ⟨20345, 20857, 1024, 29, 5, 0, false⟩, ⟨20857, 21369, 1024, 28, 5, 0, false⟩,
   ⟨21369, 22393, 1024, 28, 7, 1, false⟩, ⟨22393, 23417, 1024, 27, 6, 1, false⟩,
   ⟨23417, 24441, 1024, 26, 5, 1, false⟩, ⟨24441, 25465, 1024, 25, 6, 0, false⟩,
   ⟨25465, 26489, 1024, 24, 5, 0, false⟩, ⟨26489, 27513, 1024, 23, 5, 0, false⟩,
   ⟨27513, 28537, 1024, 22, 5, 0, false⟩, ⟨28537, 29561, 1024, 21, 5, 0, false⟩,
   ⟨29561, 30585, 1024, 20, 4, 0, false⟩, ⟨30585, 31609, 1024, 19, 4, 0, false⟩,
   ⟨31609, 32633, 1024, 18, 4, 0, false⟩, ⟨32633, 33657, 1024, 17, 4, 0, false⟩]
def pcp069_od5_s1_boxes_c2 : List OddFastBox :=
  [⟨33657, 34681, 1024, 16, 4, 0, false⟩, ⟨34681, 36729, 1024, 15, 6, 1, false⟩,
   ⟨36729, 38777, 1024, 13, 6, 0, false⟩, ⟨38777, 40825, 1024, 11, 5, 0, false⟩,
   ⟨40825, 42873, 1024, 9, 5, 0, false⟩, ⟨42873, 44921, 1024, 7, 5, 0, false⟩,
   ⟨44921, 46969, 1024, 5, 4, 0, false⟩, ⟨46969, 49152, 1024, 3, 3, 0, false⟩]
def pcp069_od5_s1_boxes : List OddFastBox :=
  pcp069_od5_s1_boxes_c0 ++ pcp069_od5_s1_boxes_c1 ++ pcp069_od5_s1_boxes_c2
private theorem pcp069_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 5 48 1 49152 1024
      8953 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 5 48 1 49152 1024
      6811 1024 (pcp069_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_59 <|
  hr
private theorem pcp069_od5_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 5 48 1 49152 1024
      33657 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 5 48 1 49152 1024
      8953 1024 (pcp069_od5_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_119 <|
  hr
private theorem pcp069_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 5 48 1 49152 1024
      33657 1024 pcp069_od5_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp069_od5_s1_127 <|
  checkOddSegFast_nil (by decide)
theorem pcp069_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp069_pPos pcp069_pNeg pcp069_pPosCol pcp069_pNegCol
      2585 2592 6300 6345 5000 5 48 1 49152 1024
      6811 1024 pcp069_od5_s1_boxes = true :=
  pcp069_od5_s1_ok_s0 <|
  pcp069_od5_s1_ok_s1 <|
  pcp069_od5_s1_ok_last

theorem pcp069_od5_s1 :
    OnRect 2585 2592 6300 6345 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp069_alpha 48 1 5
        6811 1024 49152 1024) :=
  pcp069_oddSeg 5 6811 1024 (by decide) 49152 1024 (by decide)
    pcp069_od5_s1_boxes rfl pcp069_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
