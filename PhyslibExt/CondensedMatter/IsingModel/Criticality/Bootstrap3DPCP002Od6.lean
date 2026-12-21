/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 6 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od6_s0_0 :
    pcp002_odBoxOk 6
      ⟨112, 113, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_1 :
    pcp002_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_2 :
    pcp002_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_3 :
    pcp002_odBoxOk 6
      ⟨58, 59, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_4 :
    pcp002_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_5 :
    pcp002_odBoxOk 6
      ⟨119, 120, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_6 :
    pcp002_odBoxOk 6
      ⟨120, 121, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_7 :
    pcp002_odBoxOk 6
      ⟨121, 122, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_8 :
    pcp002_odBoxOk 6
      ⟨122, 123, 16, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_9 :
    pcp002_odBoxOk 6
      ⟨246, 247, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_10 :
    pcp002_odBoxOk 6
      ⟨247, 248, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_11 :
    pcp002_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_12 :
    pcp002_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_13 :
    pcp002_odBoxOk 6
      ⟨250, 251, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_14 :
    pcp002_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_15 :
    pcp002_odBoxOk 6
      ⟨503, 504, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_16 :
    pcp002_odBoxOk 6
      ⟨504, 505, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_17 :
    pcp002_odBoxOk 6
      ⟨1010, 1011, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_18 :
    pcp002_odBoxOk 6
      ⟨1011, 1012, 128, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_19 :
    pcp002_odBoxOk 6
      ⟨2024, 2025, 256, 47, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s0_20 :
    pcp002_odBoxOk 6
      ⟨4050, 4051, 512, 47, 17, 1, false⟩ = true := by
  decide +kernel
def pcp002_od6_s0_boxes : List OddFastBox :=
  [⟨112, 113, 16, 41, 10, 1, true⟩, ⟨113, 114, 16, 41, 9, 1, true⟩, ⟨57, 58, 8, 41, 11, 1, true⟩,
   ⟨58, 59, 8, 41, 11, 1, true⟩, ⟨118, 119, 16, 41, 9, 1, true⟩, ⟨119, 120, 16, 41, 9, 1, true⟩,
   ⟨120, 121, 16, 41, 11, 1, false⟩, ⟨121, 122, 16, 41, 11, 1, false⟩,
   ⟨122, 123, 16, 41, 14, 1, false⟩, ⟨246, 247, 32, 41, 10, 1, false⟩,
   ⟨247, 248, 32, 41, 10, 1, false⟩, ⟨248, 249, 32, 41, 11, 1, false⟩,
   ⟨249, 250, 32, 41, 11, 1, false⟩, ⟨250, 251, 32, 41, 13, 1, false⟩,
   ⟨502, 503, 64, 41, 11, 1, false⟩, ⟨503, 504, 64, 41, 12, 1, false⟩,
   ⟨504, 505, 64, 41, 13, 1, false⟩, ⟨1010, 1011, 128, 41, 13, 1, false⟩,
   ⟨1011, 1012, 128, 41, 14, 1, false⟩, ⟨2024, 2025, 256, 47, 15, 1, false⟩,
   ⟨4050, 4051, 512, 47, 17, 1, false⟩]
theorem pcp002_od6_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 6 48 1 4051 512 112 16 pcp002_od6_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od6_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 6
        112 16 4051 512) :=
  pcp002_oddSeg 6 112 16 (by decide) 4051 512 (by decide)
    pcp002_od6_s0_boxes rfl pcp002_od6_s0_ok

theorem pcp002_od6_s1_0 :
    pcp002_odBoxOk 6
      ⟨4075, 4077, 512, 47, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_1 :
    pcp002_odBoxOk 6
      ⟨4077, 4081, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_2 :
    pcp002_odBoxOk 6
      ⟨4081, 4089, 512, 41, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_3 :
    pcp002_odBoxOk 6
      ⟨4089, 4097, 512, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_4 :
    pcp002_odBoxOk 6
      ⟨4097, 4105, 512, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_5 :
    pcp002_odBoxOk 6
      ⟨4105, 4121, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_6 :
    pcp002_odBoxOk 6
      ⟨4121, 4137, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_7 :
    pcp002_odBoxOk 6
      ⟨4137, 4153, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_8 :
    pcp002_odBoxOk 6
      ⟨4153, 4169, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_9 :
    pcp002_odBoxOk 6
      ⟨4169, 4201, 512, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_10 :
    pcp002_odBoxOk 6
      ⟨4201, 4233, 512, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_11 :
    pcp002_odBoxOk 6
      ⟨4233, 4265, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_12 :
    pcp002_odBoxOk 6
      ⟨4265, 4297, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_13 :
    pcp002_odBoxOk 6
      ⟨4297, 4329, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_14 :
    pcp002_odBoxOk 6
      ⟨4329, 4361, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_15 :
    pcp002_odBoxOk 6
      ⟨4361, 4393, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_16 :
    pcp002_odBoxOk 6
      ⟨4393, 4425, 512, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_17 :
    pcp002_odBoxOk 6
      ⟨4425, 4489, 512, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_18 :
    pcp002_odBoxOk 6
      ⟨4489, 4553, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_19 :
    pcp002_odBoxOk 6
      ⟨4553, 4617, 512, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_20 :
    pcp002_odBoxOk 6
      ⟨4617, 4681, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_21 :
    pcp002_odBoxOk 6
      ⟨4681, 4745, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_22 :
    pcp002_odBoxOk 6
      ⟨4745, 4809, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_23 :
    pcp002_odBoxOk 6
      ⟨4809, 4873, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_24 :
    pcp002_odBoxOk 6
      ⟨4873, 4937, 512, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_25 :
    pcp002_odBoxOk 6
      ⟨4937, 5001, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_26 :
    pcp002_odBoxOk 6
      ⟨5001, 5065, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_27 :
    pcp002_odBoxOk 6
      ⟨5065, 5129, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_28 :
    pcp002_odBoxOk 6
      ⟨5129, 5193, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_29 :
    pcp002_odBoxOk 6
      ⟨5193, 5257, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_30 :
    pcp002_odBoxOk 6
      ⟨5257, 5321, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_31 :
    pcp002_odBoxOk 6
      ⟨5321, 5385, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_32 :
    pcp002_odBoxOk 6
      ⟨5385, 5449, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_33 :
    pcp002_odBoxOk 6
      ⟨5449, 5513, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_34 :
    pcp002_odBoxOk 6
      ⟨5513, 5577, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_35 :
    pcp002_odBoxOk 6
      ⟨5577, 5641, 512, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_36 :
    pcp002_odBoxOk 6
      ⟨5641, 5705, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_37 :
    pcp002_odBoxOk 6
      ⟨5705, 5769, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_38 :
    pcp002_odBoxOk 6
      ⟨5769, 5801, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_39 :
    pcp002_odBoxOk 6
      ⟨5801, 5833, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_40 :
    pcp002_odBoxOk 6
      ⟨5833, 5865, 512, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_41 :
    pcp002_odBoxOk 6
      ⟨5865, 5897, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_42 :
    pcp002_odBoxOk 6
      ⟨5897, 5929, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_43 :
    pcp002_odBoxOk 6
      ⟨5929, 5961, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_44 :
    pcp002_odBoxOk 6
      ⟨5961, 5993, 512, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_45 :
    pcp002_odBoxOk 6
      ⟨5993, 6025, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_46 :
    pcp002_odBoxOk 6
      ⟨6025, 6057, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_47 :
    pcp002_odBoxOk 6
      ⟨6057, 6089, 512, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_48 :
    pcp002_odBoxOk 6
      ⟨6089, 6121, 512, 37, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_49 :
    pcp002_odBoxOk 6
      ⟨6121, 6137, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_50 :
    pcp002_odBoxOk 6
      ⟨6137, 6153, 512, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_51 :
    pcp002_odBoxOk 6
      ⟨6153, 6169, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_52 :
    pcp002_odBoxOk 6
      ⟨6169, 6185, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_53 :
    pcp002_odBoxOk 6
      ⟨6185, 6201, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_54 :
    pcp002_odBoxOk 6
      ⟨6201, 6217, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_55 :
    pcp002_odBoxOk 6
      ⟨6217, 6233, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_56 :
    pcp002_odBoxOk 6
      ⟨6233, 6249, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_57 :
    pcp002_odBoxOk 6
      ⟨6249, 6265, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_58 :
    pcp002_odBoxOk 6
      ⟨6265, 6281, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_59 :
    pcp002_odBoxOk 6
      ⟨6281, 6297, 512, 36, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_60 :
    pcp002_odBoxOk 6
      ⟨6297, 6313, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_61 :
    pcp002_odBoxOk 6
      ⟨6313, 6329, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_62 :
    pcp002_odBoxOk 6
      ⟨6329, 6345, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_63 :
    pcp002_odBoxOk 6
      ⟨6345, 6361, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_64 :
    pcp002_odBoxOk 6
      ⟨6361, 6393, 512, 36, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_65 :
    pcp002_odBoxOk 6
      ⟨6393, 6425, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_66 :
    pcp002_odBoxOk 6
      ⟨6425, 6457, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_67 :
    pcp002_odBoxOk 6
      ⟨6457, 6489, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_68 :
    pcp002_odBoxOk 6
      ⟨6489, 6521, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_69 :
    pcp002_odBoxOk 6
      ⟨6521, 6553, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_70 :
    pcp002_odBoxOk 6
      ⟨6553, 6585, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_71 :
    pcp002_odBoxOk 6
      ⟨6585, 6617, 512, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_72 :
    pcp002_odBoxOk 6
      ⟨6617, 6681, 512, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_73 :
    pcp002_odBoxOk 6
      ⟨6681, 6745, 512, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_74 :
    pcp002_odBoxOk 6
      ⟨6745, 6809, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_75 :
    pcp002_odBoxOk 6
      ⟨6809, 6873, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_76 :
    pcp002_odBoxOk 6
      ⟨6873, 6937, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_77 :
    pcp002_odBoxOk 6
      ⟨6937, 7001, 512, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_78 :
    pcp002_odBoxOk 6
      ⟨7001, 7065, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_79 :
    pcp002_odBoxOk 6
      ⟨7065, 7129, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_80 :
    pcp002_odBoxOk 6
      ⟨7129, 7193, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_81 :
    pcp002_odBoxOk 6
      ⟨7193, 7321, 512, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_82 :
    pcp002_odBoxOk 6
      ⟨7321, 7449, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_83 :
    pcp002_odBoxOk 6
      ⟨7449, 7577, 512, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_84 :
    pcp002_odBoxOk 6
      ⟨7577, 7705, 512, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_85 :
    pcp002_odBoxOk 6
      ⟨7705, 7833, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_86 :
    pcp002_odBoxOk 6
      ⟨7833, 7961, 512, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_87 :
    pcp002_odBoxOk 6
      ⟨7961, 8089, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_88 :
    pcp002_odBoxOk 6
      ⟨8089, 8217, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_89 :
    pcp002_odBoxOk 6
      ⟨8217, 8345, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_90 :
    pcp002_odBoxOk 6
      ⟨8345, 8473, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_91 :
    pcp002_odBoxOk 6
      ⟨8473, 8601, 512, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_92 :
    pcp002_odBoxOk 6
      ⟨8601, 8857, 512, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_93 :
    pcp002_odBoxOk 6
      ⟨8857, 9113, 512, 31, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_94 :
    pcp002_odBoxOk 6
      ⟨9113, 9369, 512, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_95 :
    pcp002_odBoxOk 6
      ⟨9369, 9625, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_96 :
    pcp002_odBoxOk 6
      ⟨9625, 9881, 512, 30, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_97 :
    pcp002_odBoxOk 6
      ⟨9881, 10137, 512, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_98 :
    pcp002_odBoxOk 6
      ⟨10137, 10393, 512, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_99 :
    pcp002_odBoxOk 6
      ⟨10393, 10649, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_100 :
    pcp002_odBoxOk 6
      ⟨10649, 10905, 512, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_101 :
    pcp002_odBoxOk 6
      ⟨10905, 11161, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_102 :
    pcp002_odBoxOk 6
      ⟨11161, 11417, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_103 :
    pcp002_odBoxOk 6
      ⟨11417, 11673, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_104 :
    pcp002_odBoxOk 6
      ⟨11673, 11929, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_105 :
    pcp002_odBoxOk 6
      ⟨11929, 12185, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_106 :
    pcp002_odBoxOk 6
      ⟨12185, 12697, 512, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_107 :
    pcp002_odBoxOk 6
      ⟨12697, 13209, 512, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_108 :
    pcp002_odBoxOk 6
      ⟨13209, 13721, 512, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_109 :
    pcp002_odBoxOk 6
      ⟨13721, 14233, 512, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_110 :
    pcp002_odBoxOk 6
      ⟨14233, 14745, 512, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_111 :
    pcp002_odBoxOk 6
      ⟨14745, 15257, 512, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_112 :
    pcp002_odBoxOk 6
      ⟨15257, 15769, 512, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_113 :
    pcp002_odBoxOk 6
      ⟨15769, 16281, 512, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_114 :
    pcp002_odBoxOk 6
      ⟨16281, 16793, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_115 :
    pcp002_odBoxOk 6
      ⟨16793, 17305, 512, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_116 :
    pcp002_odBoxOk 6
      ⟨17305, 17817, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_117 :
    pcp002_odBoxOk 6
      ⟨17817, 18329, 512, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_118 :
    pcp002_odBoxOk 6
      ⟨18329, 18841, 512, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_119 :
    pcp002_odBoxOk 6
      ⟨18841, 19353, 512, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_120 :
    pcp002_odBoxOk 6
      ⟨19353, 19865, 512, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_121 :
    pcp002_odBoxOk 6
      ⟨19865, 20377, 512, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_122 :
    pcp002_odBoxOk 6
      ⟨20377, 21401, 512, 9, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_123 :
    pcp002_odBoxOk 6
      ⟨21401, 22425, 512, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_124 :
    pcp002_odBoxOk 6
      ⟨22425, 23449, 512, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od6_s1_125 :
    pcp002_odBoxOk 6
      ⟨23449, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp002_od6_s1_boxes_c0 : List OddFastBox :=
  [⟨4075, 4077, 512, 47, 14, 1, false⟩, ⟨4077, 4081, 512, 41, 14, 1, false⟩,
   ⟨4081, 4089, 512, 41, 14, 1, false⟩, ⟨4089, 4097, 512, 41, 12, 1, false⟩,
   ⟨4097, 4105, 512, 40, 12, 1, false⟩, ⟨4105, 4121, 512, 40, 13, 1, false⟩,
   ⟨4121, 4137, 512, 40, 11, 1, false⟩, ⟨4137, 4153, 512, 40, 11, 1, false⟩,
   ⟨4153, 4169, 512, 40, 10, 1, false⟩, ⟨4169, 4201, 512, 40, 13, 1, false⟩,
   ⟨4201, 4233, 512, 40, 11, 1, false⟩, ⟨4233, 4265, 512, 40, 10, 1, false⟩,
   ⟨4265, 4297, 512, 40, 9, 1, false⟩, ⟨4297, 4329, 512, 40, 9, 1, false⟩,
   ⟨4329, 4361, 512, 40, 9, 1, false⟩, ⟨4361, 4393, 512, 40, 8, 1, false⟩,
   ⟨4393, 4425, 512, 40, 8, 1, false⟩, ⟨4425, 4489, 512, 40, 10, 1, false⟩,
   ⟨4489, 4553, 512, 40, 9, 1, false⟩, ⟨4553, 4617, 512, 40, 9, 1, false⟩,
   ⟨4617, 4681, 512, 39, 8, 1, false⟩, ⟨4681, 4745, 512, 39, 8, 1, false⟩,
   ⟨4745, 4809, 512, 39, 8, 1, false⟩, ⟨4809, 4873, 512, 39, 8, 1, false⟩,
   ⟨4873, 4937, 512, 39, 8, 1, false⟩, ⟨4937, 5001, 512, 39, 7, 1, false⟩,
   ⟨5001, 5065, 512, 39, 7, 1, false⟩, ⟨5065, 5129, 512, 39, 7, 1, false⟩,
   ⟨5129, 5193, 512, 38, 7, 1, false⟩, ⟨5193, 5257, 512, 38, 7, 1, false⟩,
   ⟨5257, 5321, 512, 38, 7, 1, false⟩, ⟨5321, 5385, 512, 38, 7, 1, false⟩,
   ⟨5385, 5449, 512, 38, 8, 1, false⟩, ⟨5449, 5513, 512, 38, 8, 1, false⟩,
   ⟨5513, 5577, 512, 38, 8, 1, false⟩, ⟨5577, 5641, 512, 38, 8, 1, false⟩,
   ⟨5641, 5705, 512, 37, 9, 1, false⟩, ⟨5705, 5769, 512, 37, 9, 1, false⟩,
   ⟨5769, 5801, 512, 37, 7, 1, false⟩, ⟨5801, 5833, 512, 37, 7, 1, false⟩,
   ⟨5833, 5865, 512, 37, 7, 1, false⟩, ⟨5865, 5897, 512, 37, 8, 1, false⟩,
   ⟨5897, 5929, 512, 37, 8, 1, false⟩, ⟨5929, 5961, 512, 37, 8, 1, false⟩,
   ⟨5961, 5993, 512, 37, 8, 1, false⟩, ⟨5993, 6025, 512, 37, 9, 1, false⟩,
   ⟨6025, 6057, 512, 37, 9, 1, false⟩, ⟨6057, 6089, 512, 37, 10, 1, false⟩,
   ⟨6089, 6121, 512, 37, 12, 1, false⟩, ⟨6121, 6137, 512, 37, 9, 1, false⟩,
   ⟨6137, 6153, 512, 37, 9, 1, false⟩, ⟨6153, 6169, 512, 36, 9, 1, false⟩,
   ⟨6169, 6185, 512, 36, 9, 1, false⟩, ⟨6185, 6201, 512, 36, 10, 1, false⟩,
   ⟨6201, 6217, 512, 36, 10, 1, false⟩, ⟨6217, 6233, 512, 36, 10, 1, false⟩,
   ⟨6233, 6249, 512, 36, 11, 1, false⟩, ⟨6249, 6265, 512, 36, 10, 1, false⟩,
   ⟨6265, 6281, 512, 36, 10, 1, false⟩, ⟨6281, 6297, 512, 36, 10, 1, false⟩]
def pcp002_od6_s1_boxes_c1 : List OddFastBox :=
  [⟨6297, 6313, 512, 36, 9, 1, false⟩, ⟨6313, 6329, 512, 36, 9, 1, false⟩,
   ⟨6329, 6345, 512, 36, 9, 1, false⟩, ⟨6345, 6361, 512, 36, 9, 1, false⟩,
   ⟨6361, 6393, 512, 36, 11, 1, false⟩, ⟨6393, 6425, 512, 36, 9, 1, false⟩,
   ⟨6425, 6457, 512, 36, 9, 1, false⟩, ⟨6457, 6489, 512, 36, 8, 1, false⟩,
   ⟨6489, 6521, 512, 36, 8, 1, false⟩, ⟨6521, 6553, 512, 36, 7, 1, false⟩,
   ⟨6553, 6585, 512, 36, 7, 1, false⟩, ⟨6585, 6617, 512, 36, 7, 1, false⟩,
   ⟨6617, 6681, 512, 36, 9, 1, false⟩, ⟨6681, 6745, 512, 35, 8, 1, false⟩,
   ⟨6745, 6809, 512, 35, 7, 1, false⟩, ⟨6809, 6873, 512, 35, 7, 1, false⟩,
   ⟨6873, 6937, 512, 35, 7, 1, false⟩, ⟨6937, 7001, 512, 35, 7, 1, false⟩,
   ⟨7001, 7065, 512, 35, 6, 1, false⟩, ⟨7065, 7129, 512, 35, 6, 1, false⟩,
   ⟨7129, 7193, 512, 35, 6, 1, false⟩, ⟨7193, 7321, 512, 34, 8, 1, false⟩,
   ⟨7321, 7449, 512, 34, 7, 1, false⟩, ⟨7449, 7577, 512, 34, 7, 1, false⟩,
   ⟨7577, 7705, 512, 34, 6, 1, false⟩, ⟨7705, 7833, 512, 33, 6, 1, false⟩,
   ⟨7833, 7961, 512, 33, 6, 1, false⟩, ⟨7961, 8089, 512, 33, 5, 1, false⟩,
   ⟨8089, 8217, 512, 33, 5, 1, false⟩, ⟨8217, 8345, 512, 32, 5, 1, false⟩,
   ⟨8345, 8473, 512, 32, 5, 1, false⟩, ⟨8473, 8601, 512, 32, 5, 1, false⟩,
   ⟨8601, 8857, 512, 32, 8, 1, false⟩, ⟨8857, 9113, 512, 31, 7, 1, false⟩,
   ⟨9113, 9369, 512, 31, 6, 1, false⟩, ⟨9369, 9625, 512, 30, 6, 1, false⟩,
   ⟨9625, 9881, 512, 30, 9, 0, false⟩, ⟨9881, 10137, 512, 29, 6, 0, false⟩,
   ⟨10137, 10393, 512, 29, 5, 0, false⟩, ⟨10393, 10649, 512, 28, 5, 0, false⟩,
   ⟨10649, 10905, 512, 28, 5, 0, false⟩, ⟨10905, 11161, 512, 27, 5, 0, false⟩,
   ⟨11161, 11417, 512, 27, 5, 0, false⟩, ⟨11417, 11673, 512, 26, 5, 0, false⟩,
   ⟨11673, 11929, 512, 26, 5, 0, false⟩, ⟨11929, 12185, 512, 25, 5, 0, false⟩,
   ⟨12185, 12697, 512, 25, 7, 1, false⟩, ⟨12697, 13209, 512, 24, 7, 0, false⟩,
   ⟨13209, 13721, 512, 23, 6, 0, false⟩, ⟨13721, 14233, 512, 22, 5, 0, false⟩,
   ⟨14233, 14745, 512, 21, 5, 0, false⟩, ⟨14745, 15257, 512, 20, 5, 0, false⟩,
   ⟨15257, 15769, 512, 19, 5, 0, false⟩, ⟨15769, 16281, 512, 18, 5, 0, false⟩,
   ⟨16281, 16793, 512, 17, 5, 0, false⟩, ⟨16793, 17305, 512, 16, 5, 0, false⟩,
   ⟨17305, 17817, 512, 15, 5, 0, false⟩, ⟨17817, 18329, 512, 14, 5, 0, false⟩,
   ⟨18329, 18841, 512, 13, 4, 0, false⟩, ⟨18841, 19353, 512, 12, 4, 0, false⟩]
def pcp002_od6_s1_boxes_c2 : List OddFastBox :=
  [⟨19353, 19865, 512, 11, 4, 0, false⟩, ⟨19865, 20377, 512, 10, 4, 0, false⟩,
   ⟨20377, 21401, 512, 9, 7, 1, false⟩, ⟨21401, 22425, 512, 7, 6, 0, false⟩,
   ⟨22425, 23449, 512, 5, 5, 0, false⟩, ⟨23449, 24576, 512, 3, 3, 0, false⟩]
def pcp002_od6_s1_boxes : List OddFastBox :=
  pcp002_od6_s1_boxes_c0 ++ pcp002_od6_s1_boxes_c1 ++ pcp002_od6_s1_boxes_c2
private theorem pcp002_od6_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 6 48 1 24576 512
      6297 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 6 48 1 24576 512
      4075 512 (pcp002_od6_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_59 <|
  hr
private theorem pcp002_od6_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 6 48 1 24576 512
      19353 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 6 48 1 24576 512
      6297 512 (pcp002_od6_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_119 <|
  hr
private theorem pcp002_od6_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 6 48 1 24576 512
      19353 512 pcp002_od6_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od6_s1_125 <|
  checkOddSegFast_nil (by decide)
theorem pcp002_od6_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 6 48 1 24576 512
      4075 512 pcp002_od6_s1_boxes = true :=
  pcp002_od6_s1_ok_s0 <|
  pcp002_od6_s1_ok_s1 <|
  pcp002_od6_s1_ok_last

theorem pcp002_od6_s1 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 6
        4075 512 24576 512) :=
  pcp002_oddSeg 6 4075 512 (by decide) 24576 512 (by decide)
    pcp002_od6_s1_boxes rfl pcp002_od6_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
