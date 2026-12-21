/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP102Core

/-!
# Parent Odd Continuum Chunk 6 for `[1027/2000,103/200]x[2169/1600,1089/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp102_od6_s0_0 :
    pcp102_odBoxOk 6
      ⟨56, 57, 8, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_1 :
    pcp102_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_2 :
    pcp102_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_3 :
    pcp102_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_4 :
    pcp102_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_5 :
    pcp102_odBoxOk 6
      ⟨118, 119, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_6 :
    pcp102_odBoxOk 6
      ⟨119, 120, 16, 41, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_7 :
    pcp102_odBoxOk 6
      ⟨240, 241, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_8 :
    pcp102_odBoxOk 6
      ⟨241, 242, 32, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_9 :
    pcp102_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_10 :
    pcp102_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_11 :
    pcp102_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_12 :
    pcp102_odBoxOk 6
      ⟨487, 488, 64, 41, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_13 :
    pcp102_odBoxOk 6
      ⟨976, 977, 128, 41, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s0_14 :
    pcp102_odBoxOk 6
      ⟨3908, 3909, 512, 47, 16, 2, false⟩ = true := by
  decide +kernel
def pcp102_od6_s0_boxes : List OddFastBox :=
  [⟨56, 57, 8, 41, 10, 1, true⟩, ⟨114, 115, 16, 41, 8, 1, true⟩, ⟨115, 116, 16, 41, 9, 1, true⟩,
   ⟨116, 117, 16, 41, 9, 1, true⟩, ⟨117, 118, 16, 41, 9, 1, true⟩,
   ⟨118, 119, 16, 41, 10, 1, true⟩, ⟨119, 120, 16, 41, 13, 1, true⟩,
   ⟨240, 241, 32, 41, 11, 1, false⟩, ⟨241, 242, 32, 41, 12, 1, false⟩,
   ⟨484, 485, 64, 41, 11, 1, false⟩, ⟨485, 486, 64, 41, 11, 1, false⟩,
   ⟨486, 487, 64, 41, 12, 1, false⟩, ⟨487, 488, 64, 41, 15, 2, false⟩,
   ⟨976, 977, 128, 41, 15, 2, false⟩, ⟨3908, 3909, 512, 47, 16, 2, false⟩]
theorem pcp102_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 6 48 1 3909 512 56 8 pcp102_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp102_od6_s0 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 6
        56 8 3909 512) :=
  pcp102_oddSeg 6 56 8 (by decide) 3909 512 (by decide)
    pcp102_od6_s0_boxes rfl pcp102_od6_s0_ok

theorem pcp102_od6_s1_0 :
    pcp102_odBoxOk 6
      ⟨3949, 3951, 512, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_1 :
    pcp102_odBoxOk 6
      ⟨3951, 3955, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_2 :
    pcp102_odBoxOk 6
      ⟨3955, 3963, 512, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_3 :
    pcp102_odBoxOk 6
      ⟨3963, 3971, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_4 :
    pcp102_odBoxOk 6
      ⟨3971, 3987, 512, 41, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_5 :
    pcp102_odBoxOk 6
      ⟨3987, 4003, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_6 :
    pcp102_odBoxOk 6
      ⟨4003, 4019, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_7 :
    pcp102_odBoxOk 6
      ⟨4019, 4035, 512, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_8 :
    pcp102_odBoxOk 6
      ⟨4035, 4051, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_9 :
    pcp102_odBoxOk 6
      ⟨4051, 4083, 512, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_10 :
    pcp102_odBoxOk 6
      ⟨4083, 4115, 512, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_11 :
    pcp102_odBoxOk 6
      ⟨4115, 4147, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_12 :
    pcp102_odBoxOk 6
      ⟨4147, 4179, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_13 :
    pcp102_odBoxOk 6
      ⟨4179, 4211, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_14 :
    pcp102_odBoxOk 6
      ⟨4211, 4243, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_15 :
    pcp102_odBoxOk 6
      ⟨4243, 4275, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_16 :
    pcp102_odBoxOk 6
      ⟨4275, 4339, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_17 :
    pcp102_odBoxOk 6
      ⟨4339, 4403, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_18 :
    pcp102_odBoxOk 6
      ⟨4403, 4467, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_19 :
    pcp102_odBoxOk 6
      ⟨4467, 4531, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_20 :
    pcp102_odBoxOk 6
      ⟨4531, 4595, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_21 :
    pcp102_odBoxOk 6
      ⟨4595, 4659, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_22 :
    pcp102_odBoxOk 6
      ⟨4659, 4723, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_23 :
    pcp102_odBoxOk 6
      ⟨4723, 4787, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_24 :
    pcp102_odBoxOk 6
      ⟨4787, 4851, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_25 :
    pcp102_odBoxOk 6
      ⟨4851, 4915, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_26 :
    pcp102_odBoxOk 6
      ⟨4915, 4979, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_27 :
    pcp102_odBoxOk 6
      ⟨4979, 5043, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_28 :
    pcp102_odBoxOk 6
      ⟨5043, 5107, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_29 :
    pcp102_odBoxOk 6
      ⟨5107, 5171, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_30 :
    pcp102_odBoxOk 6
      ⟨5171, 5235, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_31 :
    pcp102_odBoxOk 6
      ⟨5235, 5299, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_32 :
    pcp102_odBoxOk 6
      ⟨5299, 5363, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_33 :
    pcp102_odBoxOk 6
      ⟨5363, 5427, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_34 :
    pcp102_odBoxOk 6
      ⟨5427, 5491, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_35 :
    pcp102_odBoxOk 6
      ⟨5491, 5555, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_36 :
    pcp102_odBoxOk 6
      ⟨5555, 5619, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_37 :
    pcp102_odBoxOk 6
      ⟨5619, 5683, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_38 :
    pcp102_odBoxOk 6
      ⟨5683, 5747, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_39 :
    pcp102_odBoxOk 6
      ⟨5747, 5811, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_40 :
    pcp102_odBoxOk 6
      ⟨5811, 5875, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_41 :
    pcp102_odBoxOk 6
      ⟨5875, 5907, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_42 :
    pcp102_odBoxOk 6
      ⟨5907, 5939, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_43 :
    pcp102_odBoxOk 6
      ⟨5939, 5971, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_44 :
    pcp102_odBoxOk 6
      ⟨5971, 6003, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_45 :
    pcp102_odBoxOk 6
      ⟨6003, 6035, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_46 :
    pcp102_odBoxOk 6
      ⟨6035, 6067, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_47 :
    pcp102_odBoxOk 6
      ⟨6067, 6099, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_48 :
    pcp102_odBoxOk 6
      ⟨6099, 6131, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_49 :
    pcp102_odBoxOk 6
      ⟨6131, 6163, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_50 :
    pcp102_odBoxOk 6
      ⟨6163, 6195, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_51 :
    pcp102_odBoxOk 6
      ⟨6195, 6227, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_52 :
    pcp102_odBoxOk 6
      ⟨6227, 6259, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_53 :
    pcp102_odBoxOk 6
      ⟨6259, 6291, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_54 :
    pcp102_odBoxOk 6
      ⟨6291, 6355, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_55 :
    pcp102_odBoxOk 6
      ⟨6355, 6419, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_56 :
    pcp102_odBoxOk 6
      ⟨6419, 6483, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_57 :
    pcp102_odBoxOk 6
      ⟨6483, 6547, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_58 :
    pcp102_odBoxOk 6
      ⟨6547, 6611, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_59 :
    pcp102_odBoxOk 6
      ⟨6611, 6675, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_60 :
    pcp102_odBoxOk 6
      ⟨6675, 6739, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_61 :
    pcp102_odBoxOk 6
      ⟨6739, 6803, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_62 :
    pcp102_odBoxOk 6
      ⟨6803, 6867, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_63 :
    pcp102_odBoxOk 6
      ⟨6867, 6931, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_64 :
    pcp102_odBoxOk 6
      ⟨6931, 7059, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_65 :
    pcp102_odBoxOk 6
      ⟨7059, 7187, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_66 :
    pcp102_odBoxOk 6
      ⟨7187, 7315, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_67 :
    pcp102_odBoxOk 6
      ⟨7315, 7443, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_68 :
    pcp102_odBoxOk 6
      ⟨7443, 7571, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_69 :
    pcp102_odBoxOk 6
      ⟨7571, 7699, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_70 :
    pcp102_odBoxOk 6
      ⟨7699, 7827, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_71 :
    pcp102_odBoxOk 6
      ⟨7827, 7955, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_72 :
    pcp102_odBoxOk 6
      ⟨7955, 8083, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_73 :
    pcp102_odBoxOk 6
      ⟨8083, 8339, 512, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_74 :
    pcp102_odBoxOk 6
      ⟨8339, 8595, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_75 :
    pcp102_odBoxOk 6
      ⟨8595, 8851, 512, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_76 :
    pcp102_odBoxOk 6
      ⟨8851, 9107, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_77 :
    pcp102_odBoxOk 6
      ⟨9107, 9363, 512, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_78 :
    pcp102_odBoxOk 6
      ⟨9363, 9619, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_79 :
    pcp102_odBoxOk 6
      ⟨9619, 9875, 512, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_80 :
    pcp102_odBoxOk 6
      ⟨9875, 10131, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_81 :
    pcp102_odBoxOk 6
      ⟨10131, 10387, 512, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_82 :
    pcp102_odBoxOk 6
      ⟨10387, 10899, 512, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_83 :
    pcp102_odBoxOk 6
      ⟨10899, 11411, 512, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_84 :
    pcp102_odBoxOk 6
      ⟨11411, 11923, 512, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_85 :
    pcp102_odBoxOk 6
      ⟨11923, 12435, 512, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_86 :
    pcp102_odBoxOk 6
      ⟨12435, 12947, 512, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_87 :
    pcp102_odBoxOk 6
      ⟨12947, 13459, 512, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_88 :
    pcp102_odBoxOk 6
      ⟨13459, 13971, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_89 :
    pcp102_odBoxOk 6
      ⟨13971, 14483, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_90 :
    pcp102_odBoxOk 6
      ⟨14483, 14995, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_91 :
    pcp102_odBoxOk 6
      ⟨14995, 16019, 512, 19, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_92 :
    pcp102_odBoxOk 6
      ⟨16019, 17043, 512, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_93 :
    pcp102_odBoxOk 6
      ⟨17043, 18067, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_94 :
    pcp102_odBoxOk 6
      ⟨18067, 19091, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_95 :
    pcp102_odBoxOk 6
      ⟨19091, 20115, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_96 :
    pcp102_odBoxOk 6
      ⟨20115, 21139, 512, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_97 :
    pcp102_odBoxOk 6
      ⟨21139, 22163, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_98 :
    pcp102_odBoxOk 6
      ⟨22163, 23187, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp102_od6_s1_99 :
    pcp102_odBoxOk 6
      ⟨23187, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp102_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨3949, 3951, 512, 47, 15, 1, false⟩, ⟨3951, 3955, 512, 41, 13, 1, false⟩,
   ⟨3955, 3963, 512, 41, 13, 1, false⟩, ⟨3963, 3971, 512, 41, 11, 1, false⟩,
   ⟨3971, 3987, 512, 41, 15, 1, false⟩, ⟨3987, 4003, 512, 41, 11, 1, false⟩,
   ⟨4003, 4019, 512, 41, 10, 1, false⟩, ⟨4019, 4035, 512, 41, 10, 1, false⟩,
   ⟨4035, 4051, 512, 41, 9, 1, false⟩, ⟨4051, 4083, 512, 41, 11, 1, false⟩,
   ⟨4083, 4115, 512, 41, 9, 1, false⟩, ⟨4115, 4147, 512, 40, 9, 1, false⟩,
   ⟨4147, 4179, 512, 40, 9, 1, false⟩, ⟨4179, 4211, 512, 40, 8, 1, false⟩,
   ⟨4211, 4243, 512, 40, 8, 1, false⟩, ⟨4243, 4275, 512, 40, 7, 1, false⟩,
   ⟨4275, 4339, 512, 40, 10, 1, false⟩, ⟨4339, 4403, 512, 40, 9, 1, false⟩,
   ⟨4403, 4467, 512, 40, 8, 1, false⟩, ⟨4467, 4531, 512, 40, 8, 1, false⟩,
   ⟨4531, 4595, 512, 40, 7, 1, false⟩, ⟨4595, 4659, 512, 40, 7, 1, false⟩,
   ⟨4659, 4723, 512, 39, 7, 1, false⟩, ⟨4723, 4787, 512, 39, 7, 1, false⟩,
   ⟨4787, 4851, 512, 39, 7, 1, false⟩, ⟨4851, 4915, 512, 39, 7, 1, false⟩,
   ⟨4915, 4979, 512, 39, 7, 1, false⟩, ⟨4979, 5043, 512, 39, 7, 1, false⟩,
   ⟨5043, 5107, 512, 39, 7, 1, false⟩, ⟨5107, 5171, 512, 39, 7, 1, false⟩,
   ⟨5171, 5235, 512, 38, 7, 1, false⟩, ⟨5235, 5299, 512, 38, 7, 1, false⟩,
   ⟨5299, 5363, 512, 38, 7, 1, false⟩, ⟨5363, 5427, 512, 38, 7, 1, false⟩,
   ⟨5427, 5491, 512, 38, 7, 1, false⟩, ⟨5491, 5555, 512, 38, 7, 1, false⟩,
   ⟨5555, 5619, 512, 38, 7, 1, false⟩, ⟨5619, 5683, 512, 38, 8, 1, false⟩,
   ⟨5683, 5747, 512, 37, 8, 1, false⟩, ⟨5747, 5811, 512, 37, 9, 1, false⟩,
   ⟨5811, 5875, 512, 37, 9, 1, false⟩, ⟨5875, 5907, 512, 37, 7, 1, false⟩,
   ⟨5907, 5939, 512, 37, 7, 1, false⟩, ⟨5939, 5971, 512, 37, 7, 1, false⟩,
   ⟨5971, 6003, 512, 37, 7, 1, false⟩, ⟨6003, 6035, 512, 37, 7, 1, false⟩,
   ⟨6035, 6067, 512, 37, 7, 1, false⟩, ⟨6067, 6099, 512, 37, 7, 1, false⟩,
   ⟨6099, 6131, 512, 37, 7, 1, false⟩, ⟨6131, 6163, 512, 37, 7, 1, false⟩,
   ⟨6163, 6195, 512, 36, 7, 1, false⟩, ⟨6195, 6227, 512, 36, 7, 1, false⟩,
   ⟨6227, 6259, 512, 36, 7, 1, false⟩, ⟨6259, 6291, 512, 36, 7, 1, false⟩,
   ⟨6291, 6355, 512, 36, 10, 1, false⟩, ⟨6355, 6419, 512, 36, 9, 1, false⟩,
   ⟨6419, 6483, 512, 36, 8, 1, false⟩, ⟨6483, 6547, 512, 36, 7, 1, false⟩,
   ⟨6547, 6611, 512, 36, 7, 1, false⟩, ⟨6611, 6675, 512, 36, 7, 1, false⟩]
def pcp102_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6675, 6739, 512, 35, 7, 1, false⟩, ⟨6739, 6803, 512, 35, 7, 1, false⟩,
   ⟨6803, 6867, 512, 35, 6, 1, false⟩, ⟨6867, 6931, 512, 35, 6, 1, false⟩,
   ⟨6931, 7059, 512, 35, 8, 1, false⟩, ⟨7059, 7187, 512, 35, 7, 1, false⟩,
   ⟨7187, 7315, 512, 34, 7, 1, false⟩, ⟨7315, 7443, 512, 34, 6, 1, false⟩,
   ⟨7443, 7571, 512, 34, 6, 1, false⟩, ⟨7571, 7699, 512, 34, 5, 1, false⟩,
   ⟨7699, 7827, 512, 33, 5, 1, false⟩, ⟨7827, 7955, 512, 33, 5, 1, false⟩,
   ⟨7955, 8083, 512, 33, 5, 1, false⟩, ⟨8083, 8339, 512, 33, 7, 1, false⟩,
   ⟨8339, 8595, 512, 32, 6, 1, false⟩, ⟨8595, 8851, 512, 32, 6, 1, false⟩,
   ⟨8851, 9107, 512, 31, 5, 1, false⟩, ⟨9107, 9363, 512, 31, 5, 1, false⟩,
   ⟨9363, 9619, 512, 30, 5, 1, false⟩, ⟨9619, 9875, 512, 30, 5, 1, false⟩,
   ⟨9875, 10131, 512, 29, 5, 1, false⟩, ⟨10131, 10387, 512, 29, 5, 1, false⟩,
   ⟨10387, 10899, 512, 28, 7, 1, false⟩, ⟨10899, 11411, 512, 27, 6, 1, false⟩,
   ⟨11411, 11923, 512, 26, 5, 1, false⟩, ⟨11923, 12435, 512, 25, 6, 0, false⟩,
   ⟨12435, 12947, 512, 24, 5, 0, false⟩, ⟨12947, 13459, 512, 23, 5, 0, false⟩,
   ⟨13459, 13971, 512, 22, 5, 0, false⟩, ⟨13971, 14483, 512, 21, 4, 0, false⟩,
   ⟨14483, 14995, 512, 20, 4, 0, false⟩, ⟨14995, 16019, 512, 19, 7, 1, false⟩,
   ⟨16019, 17043, 512, 17, 6, 0, false⟩, ⟨17043, 18067, 512, 15, 5, 0, false⟩,
   ⟨18067, 19091, 512, 13, 5, 0, false⟩, ⟨19091, 20115, 512, 11, 5, 0, false⟩,
   ⟨20115, 21139, 512, 9, 5, 0, false⟩, ⟨21139, 22163, 512, 7, 4, 0, false⟩,
   ⟨22163, 23187, 512, 5, 4, 0, false⟩, ⟨23187, 24576, 512, 3, 3, 0, false⟩]
def pcp102_od6_s1_boxes : List OddFastBox :=
  pcp102_od6_s1_boxes_c0 ++ pcp102_od6_s1_boxes_c1
private theorem pcp102_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 6 48 1 24576 512
      6675 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 6 48 1 24576 512
      3949 512 (pcp102_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_59 <|
  hr
private theorem pcp102_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 6 48 1 24576 512
      6675 512 pcp102_od6_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp102_od6_s1_99 <|
  checkOddSegFast_nil (by decide)
theorem pcp102_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp102_pPos pcp102_pNeg pcp102_pPosCol pcp102_pNegCol
      4108 4120 10845 10890 8000 6 48 1 24576 512
      3949 512 pcp102_od6_s1_boxes = true :=
  pcp102_od6_s1_ok_s0 <|
  pcp102_od6_s1_ok_last

theorem pcp102_od6_s1 :
    OnRect 4108 4120 10845 10890 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp102_alpha 48 1 6
        3949 512 24576 512) :=
  pcp102_oddSeg 6 3949 512 (by decide) 24576 512 (by decide)
    pcp102_od6_s1_boxes rfl pcp102_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
