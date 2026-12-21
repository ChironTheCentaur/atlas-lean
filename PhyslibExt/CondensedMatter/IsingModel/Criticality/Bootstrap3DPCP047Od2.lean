/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP047Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[5553/4000,2783/2000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp047_od2_s0_0 :
    pcp047_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_1 :
    pcp047_odBoxOk 2
      ⟨25, 26, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_2 :
    pcp047_odBoxOk 2
      ⟨52, 53, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_3 :
    pcp047_odBoxOk 2
      ⟨53, 54, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_4 :
    pcp047_odBoxOk 2
      ⟨54, 55, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_5 :
    pcp047_odBoxOk 2
      ⟨55, 56, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_6 :
    pcp047_odBoxOk 2
      ⟨112, 113, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_7 :
    pcp047_odBoxOk 2
      ⟨113, 114, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_8 :
    pcp047_odBoxOk 2
      ⟨114, 115, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_9 :
    pcp047_odBoxOk 2
      ⟨115, 116, 32, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_10 :
    pcp047_odBoxOk 2
      ⟨116, 117, 32, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_11 :
    pcp047_odBoxOk 2
      ⟨117, 118, 32, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_12 :
    pcp047_odBoxOk 2
      ⟨236, 237, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_13 :
    pcp047_odBoxOk 2
      ⟨237, 238, 64, 45, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_14 :
    pcp047_odBoxOk 2
      ⟨238, 239, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_15 :
    pcp047_odBoxOk 2
      ⟨239, 240, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_16 :
    pcp047_odBoxOk 2
      ⟨240, 241, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_17 :
    pcp047_odBoxOk 2
      ⟨241, 242, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_18 :
    pcp047_odBoxOk 2
      ⟨242, 243, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_19 :
    pcp047_odBoxOk 2
      ⟨486, 487, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_20 :
    pcp047_odBoxOk 2
      ⟨487, 488, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_21 :
    pcp047_odBoxOk 2
      ⟨976, 977, 256, 51, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_22 :
    pcp047_odBoxOk 2
      ⟨1954, 1955, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s0_23 :
    pcp047_odBoxOk 2
      ⟨3910, 3911, 1024, 51, 17, 1, false⟩ = true := by
  decide +kernel
def pcp047_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 1, true⟩, ⟨25, 26, 8, 45, 12, 4, true⟩, ⟨52, 53, 16, 45, 10, 1, true⟩,
   ⟨53, 54, 16, 45, 11, 1, true⟩, ⟨54, 55, 16, 45, 11, 1, true⟩, ⟨55, 56, 16, 45, 12, 1, true⟩,
   ⟨112, 113, 32, 45, 11, 1, false⟩, ⟨113, 114, 32, 45, 12, 1, false⟩,
   ⟨114, 115, 32, 45, 12, 1, false⟩, ⟨115, 116, 32, 45, 12, 1, false⟩,
   ⟨116, 117, 32, 45, 13, 1, false⟩, ⟨117, 118, 32, 45, 14, 1, false⟩,
   ⟨236, 237, 64, 45, 12, 1, false⟩, ⟨237, 238, 64, 45, 12, 1, false⟩,
   ⟨238, 239, 64, 45, 13, 1, false⟩, ⟨239, 240, 64, 45, 13, 1, false⟩,
   ⟨240, 241, 64, 45, 13, 1, false⟩, ⟨241, 242, 64, 45, 14, 1, false⟩,
   ⟨242, 243, 64, 45, 15, 1, false⟩, ⟨486, 487, 128, 45, 14, 1, false⟩,
   ⟨487, 488, 128, 45, 15, 1, false⟩, ⟨976, 977, 256, 51, 15, 1, false⟩,
   ⟨1954, 1955, 512, 51, 16, 1, false⟩, ⟨3910, 3911, 1024, 51, 17, 1, false⟩]
theorem pcp047_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 3911 1024 24 8 pcp047_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp047_od2_s0 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 2
        24 8 3911 1024) :=
  pcp047_oddSeg 2 24 8 (by decide) 3911 1024 (by decide)
    pcp047_od2_s0_boxes rfl pcp047_od2_s0_ok

theorem pcp047_od2_s1_0 :
    pcp047_odBoxOk 2
      ⟨5479, 5481, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_1 :
    pcp047_odBoxOk 2
      ⟨5481, 5485, 1024, 49, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_2 :
    pcp047_odBoxOk 2
      ⟨5485, 5489, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_3 :
    pcp047_odBoxOk 2
      ⟨5489, 5497, 1024, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_4 :
    pcp047_odBoxOk 2
      ⟨5497, 5505, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_5 :
    pcp047_odBoxOk 2
      ⟨5505, 5513, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_6 :
    pcp047_odBoxOk 2
      ⟨5513, 5521, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_7 :
    pcp047_odBoxOk 2
      ⟨5521, 5529, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_8 :
    pcp047_odBoxOk 2
      ⟨5529, 5537, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_9 :
    pcp047_odBoxOk 2
      ⟨5537, 5545, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_10 :
    pcp047_odBoxOk 2
      ⟨5545, 5553, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_11 :
    pcp047_odBoxOk 2
      ⟨5553, 5561, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_12 :
    pcp047_odBoxOk 2
      ⟨5561, 5577, 1024, 43, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_13 :
    pcp047_odBoxOk 2
      ⟨5577, 5593, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_14 :
    pcp047_odBoxOk 2
      ⟨5593, 5609, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_15 :
    pcp047_odBoxOk 2
      ⟨5609, 5625, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_16 :
    pcp047_odBoxOk 2
      ⟨5625, 5641, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_17 :
    pcp047_odBoxOk 2
      ⟨5641, 5657, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_18 :
    pcp047_odBoxOk 2
      ⟨5657, 5673, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_19 :
    pcp047_odBoxOk 2
      ⟨5673, 5689, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_20 :
    pcp047_odBoxOk 2
      ⟨5689, 5705, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_21 :
    pcp047_odBoxOk 2
      ⟨5705, 5721, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_22 :
    pcp047_odBoxOk 2
      ⟨5721, 5737, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_23 :
    pcp047_odBoxOk 2
      ⟨5737, 5753, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_24 :
    pcp047_odBoxOk 2
      ⟨5753, 5769, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_25 :
    pcp047_odBoxOk 2
      ⟨5769, 5785, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_26 :
    pcp047_odBoxOk 2
      ⟨5785, 5801, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_27 :
    pcp047_odBoxOk 2
      ⟨5801, 5817, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_28 :
    pcp047_odBoxOk 2
      ⟨5817, 5833, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_29 :
    pcp047_odBoxOk 2
      ⟨5833, 5849, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_30 :
    pcp047_odBoxOk 2
      ⟨5849, 5865, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_31 :
    pcp047_odBoxOk 2
      ⟨5865, 5881, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_32 :
    pcp047_odBoxOk 2
      ⟨5881, 5897, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_33 :
    pcp047_odBoxOk 2
      ⟨5897, 5913, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_34 :
    pcp047_odBoxOk 2
      ⟨5913, 5929, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_35 :
    pcp047_odBoxOk 2
      ⟨5929, 5945, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_36 :
    pcp047_odBoxOk 2
      ⟨5945, 5961, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_37 :
    pcp047_odBoxOk 2
      ⟨5961, 5977, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_38 :
    pcp047_odBoxOk 2
      ⟨5977, 5993, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_39 :
    pcp047_odBoxOk 2
      ⟨5993, 6009, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_40 :
    pcp047_odBoxOk 2
      ⟨6009, 6025, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_41 :
    pcp047_odBoxOk 2
      ⟨6025, 6041, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_42 :
    pcp047_odBoxOk 2
      ⟨6041, 6057, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_43 :
    pcp047_odBoxOk 2
      ⟨6057, 6089, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_44 :
    pcp047_odBoxOk 2
      ⟨6089, 6121, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_45 :
    pcp047_odBoxOk 2
      ⟨6121, 6153, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_46 :
    pcp047_odBoxOk 2
      ⟨6153, 6185, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_47 :
    pcp047_odBoxOk 2
      ⟨6185, 6217, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_48 :
    pcp047_odBoxOk 2
      ⟨6217, 6249, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_49 :
    pcp047_odBoxOk 2
      ⟨6249, 6281, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_50 :
    pcp047_odBoxOk 2
      ⟨6281, 6313, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_51 :
    pcp047_odBoxOk 2
      ⟨6313, 6345, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_52 :
    pcp047_odBoxOk 2
      ⟨6345, 6377, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_53 :
    pcp047_odBoxOk 2
      ⟨6377, 6409, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_54 :
    pcp047_odBoxOk 2
      ⟨6409, 6441, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_55 :
    pcp047_odBoxOk 2
      ⟨6441, 6473, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_56 :
    pcp047_odBoxOk 2
      ⟨6473, 6505, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_57 :
    pcp047_odBoxOk 2
      ⟨6505, 6537, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_58 :
    pcp047_odBoxOk 2
      ⟨6537, 6569, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_59 :
    pcp047_odBoxOk 2
      ⟨6569, 6601, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_60 :
    pcp047_odBoxOk 2
      ⟨6601, 6633, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_61 :
    pcp047_odBoxOk 2
      ⟨6633, 6665, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_62 :
    pcp047_odBoxOk 2
      ⟨6665, 6697, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_63 :
    pcp047_odBoxOk 2
      ⟨6697, 6729, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_64 :
    pcp047_odBoxOk 2
      ⟨6729, 6761, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_65 :
    pcp047_odBoxOk 2
      ⟨6761, 6793, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_66 :
    pcp047_odBoxOk 2
      ⟨6793, 6825, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_67 :
    pcp047_odBoxOk 2
      ⟨6825, 6857, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_68 :
    pcp047_odBoxOk 2
      ⟨6857, 6889, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_69 :
    pcp047_odBoxOk 2
      ⟨6889, 6921, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_70 :
    pcp047_odBoxOk 2
      ⟨6921, 6953, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_71 :
    pcp047_odBoxOk 2
      ⟨6953, 6985, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_72 :
    pcp047_odBoxOk 2
      ⟨6985, 7017, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_73 :
    pcp047_odBoxOk 2
      ⟨7017, 7049, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_74 :
    pcp047_odBoxOk 2
      ⟨7049, 7081, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_75 :
    pcp047_odBoxOk 2
      ⟨7081, 7113, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_76 :
    pcp047_odBoxOk 2
      ⟨7113, 7145, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_77 :
    pcp047_odBoxOk 2
      ⟨7145, 7177, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_78 :
    pcp047_odBoxOk 2
      ⟨7177, 7209, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_79 :
    pcp047_odBoxOk 2
      ⟨7209, 7241, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_80 :
    pcp047_odBoxOk 2
      ⟨7241, 7273, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_81 :
    pcp047_odBoxOk 2
      ⟨7273, 7305, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_82 :
    pcp047_odBoxOk 2
      ⟨7305, 7337, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_83 :
    pcp047_odBoxOk 2
      ⟨7337, 7369, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_84 :
    pcp047_odBoxOk 2
      ⟨7369, 7401, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_85 :
    pcp047_odBoxOk 2
      ⟨7401, 7433, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_86 :
    pcp047_odBoxOk 2
      ⟨7433, 7465, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_87 :
    pcp047_odBoxOk 2
      ⟨7465, 7497, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_88 :
    pcp047_odBoxOk 2
      ⟨7497, 7529, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_89 :
    pcp047_odBoxOk 2
      ⟨7529, 7561, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_90 :
    pcp047_odBoxOk 2
      ⟨7561, 7593, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_91 :
    pcp047_odBoxOk 2
      ⟨7593, 7625, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_92 :
    pcp047_odBoxOk 2
      ⟨7625, 7657, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_93 :
    pcp047_odBoxOk 2
      ⟨7657, 7721, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_94 :
    pcp047_odBoxOk 2
      ⟨7721, 7785, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_95 :
    pcp047_odBoxOk 2
      ⟨7785, 7849, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_96 :
    pcp047_odBoxOk 2
      ⟨7849, 7913, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_97 :
    pcp047_odBoxOk 2
      ⟨7913, 7977, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_98 :
    pcp047_odBoxOk 2
      ⟨7977, 8041, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_99 :
    pcp047_odBoxOk 2
      ⟨8041, 8105, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_100 :
    pcp047_odBoxOk 2
      ⟨8105, 8169, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_101 :
    pcp047_odBoxOk 2
      ⟨8169, 8233, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_102 :
    pcp047_odBoxOk 2
      ⟨8233, 8297, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_103 :
    pcp047_odBoxOk 2
      ⟨8297, 8361, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_104 :
    pcp047_odBoxOk 2
      ⟨8361, 8425, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_105 :
    pcp047_odBoxOk 2
      ⟨8425, 8489, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_106 :
    pcp047_odBoxOk 2
      ⟨8489, 8553, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_107 :
    pcp047_odBoxOk 2
      ⟨8553, 8617, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_108 :
    pcp047_odBoxOk 2
      ⟨8617, 8681, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_109 :
    pcp047_odBoxOk 2
      ⟨8681, 8745, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_110 :
    pcp047_odBoxOk 2
      ⟨8745, 8809, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_111 :
    pcp047_odBoxOk 2
      ⟨8809, 8873, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_112 :
    pcp047_odBoxOk 2
      ⟨8873, 8937, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_113 :
    pcp047_odBoxOk 2
      ⟨8937, 9001, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_114 :
    pcp047_odBoxOk 2
      ⟨9001, 9065, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_115 :
    pcp047_odBoxOk 2
      ⟨9065, 9193, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_116 :
    pcp047_odBoxOk 2
      ⟨9193, 9321, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_117 :
    pcp047_odBoxOk 2
      ⟨9321, 9449, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_118 :
    pcp047_odBoxOk 2
      ⟨9449, 9577, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_119 :
    pcp047_odBoxOk 2
      ⟨9577, 9705, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_120 :
    pcp047_odBoxOk 2
      ⟨9705, 9833, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_121 :
    pcp047_odBoxOk 2
      ⟨9833, 9961, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_122 :
    pcp047_odBoxOk 2
      ⟨9961, 10089, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_123 :
    pcp047_odBoxOk 2
      ⟨10089, 10217, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_124 :
    pcp047_odBoxOk 2
      ⟨10217, 10345, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_125 :
    pcp047_odBoxOk 2
      ⟨10345, 10473, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_126 :
    pcp047_odBoxOk 2
      ⟨10473, 10601, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_127 :
    pcp047_odBoxOk 2
      ⟨10601, 10729, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_128 :
    pcp047_odBoxOk 2
      ⟨10729, 10857, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_129 :
    pcp047_odBoxOk 2
      ⟨10857, 10985, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_130 :
    pcp047_odBoxOk 2
      ⟨10985, 11113, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_131 :
    pcp047_odBoxOk 2
      ⟨11113, 11241, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_132 :
    pcp047_odBoxOk 2
      ⟨11241, 11369, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_133 :
    pcp047_odBoxOk 2
      ⟨11369, 11497, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_134 :
    pcp047_odBoxOk 2
      ⟨11497, 11753, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_135 :
    pcp047_odBoxOk 2
      ⟨11753, 12009, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_136 :
    pcp047_odBoxOk 2
      ⟨12009, 12265, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_137 :
    pcp047_odBoxOk 2
      ⟨12265, 12521, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_138 :
    pcp047_odBoxOk 2
      ⟨12521, 12777, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_139 :
    pcp047_odBoxOk 2
      ⟨12777, 13033, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_140 :
    pcp047_odBoxOk 2
      ⟨13033, 13289, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_141 :
    pcp047_odBoxOk 2
      ⟨13289, 13545, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_142 :
    pcp047_odBoxOk 2
      ⟨13545, 13801, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_143 :
    pcp047_odBoxOk 2
      ⟨13801, 14057, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_144 :
    pcp047_odBoxOk 2
      ⟨14057, 14313, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_145 :
    pcp047_odBoxOk 2
      ⟨14313, 14569, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_146 :
    pcp047_odBoxOk 2
      ⟨14569, 14825, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_147 :
    pcp047_odBoxOk 2
      ⟨14825, 15081, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_148 :
    pcp047_odBoxOk 2
      ⟨15081, 15337, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_149 :
    pcp047_odBoxOk 2
      ⟨15337, 15593, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_150 :
    pcp047_odBoxOk 2
      ⟨15593, 15849, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_151 :
    pcp047_odBoxOk 2
      ⟨15849, 16105, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_152 :
    pcp047_odBoxOk 2
      ⟨16105, 16617, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_153 :
    pcp047_odBoxOk 2
      ⟨16617, 17129, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_154 :
    pcp047_odBoxOk 2
      ⟨17129, 17641, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_155 :
    pcp047_odBoxOk 2
      ⟨17641, 18153, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_156 :
    pcp047_odBoxOk 2
      ⟨18153, 18665, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_157 :
    pcp047_odBoxOk 2
      ⟨18665, 19177, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_158 :
    pcp047_odBoxOk 2
      ⟨19177, 19689, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_159 :
    pcp047_odBoxOk 2
      ⟨19689, 20201, 1024, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_160 :
    pcp047_odBoxOk 2
      ⟨20201, 20713, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_161 :
    pcp047_odBoxOk 2
      ⟨20713, 21225, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_162 :
    pcp047_odBoxOk 2
      ⟨21225, 21737, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_163 :
    pcp047_odBoxOk 2
      ⟨21737, 22249, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_164 :
    pcp047_odBoxOk 2
      ⟨22249, 22761, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_165 :
    pcp047_odBoxOk 2
      ⟨22761, 23273, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_166 :
    pcp047_odBoxOk 2
      ⟨23273, 23785, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_167 :
    pcp047_odBoxOk 2
      ⟨23785, 24297, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_168 :
    pcp047_odBoxOk 2
      ⟨24297, 24809, 1024, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_169 :
    pcp047_odBoxOk 2
      ⟨24809, 25833, 1024, 24, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_170 :
    pcp047_odBoxOk 2
      ⟨25833, 26857, 1024, 23, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_171 :
    pcp047_odBoxOk 2
      ⟨26857, 27881, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_172 :
    pcp047_odBoxOk 2
      ⟨27881, 28905, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_173 :
    pcp047_odBoxOk 2
      ⟨28905, 29929, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_174 :
    pcp047_odBoxOk 2
      ⟨29929, 30953, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_175 :
    pcp047_odBoxOk 2
      ⟨30953, 31977, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_176 :
    pcp047_odBoxOk 2
      ⟨31977, 33001, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_177 :
    pcp047_odBoxOk 2
      ⟨33001, 34025, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_178 :
    pcp047_odBoxOk 2
      ⟨34025, 35049, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_179 :
    pcp047_odBoxOk 2
      ⟨35049, 36073, 1024, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_180 :
    pcp047_odBoxOk 2
      ⟨36073, 37097, 1024, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_181 :
    pcp047_odBoxOk 2
      ⟨37097, 38121, 1024, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_182 :
    pcp047_odBoxOk 2
      ⟨38121, 39145, 1024, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_183 :
    pcp047_odBoxOk 2
      ⟨39145, 40169, 1024, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_184 :
    pcp047_odBoxOk 2
      ⟨40169, 41193, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_185 :
    pcp047_odBoxOk 2
      ⟨41193, 43241, 1024, 8, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_186 :
    pcp047_odBoxOk 2
      ⟨43241, 45289, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_187 :
    pcp047_odBoxOk 2
      ⟨90578, 94441, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp047_od2_s1_188 :
    pcp047_odBoxOk 2
      ⟨94441, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp047_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5479, 5481, 1024, 49, 17, 1, false⟩, ⟨5481, 5485, 1024, 49, 17, 1, false⟩,
   ⟨5485, 5489, 1024, 49, 15, 1, false⟩, ⟨5489, 5497, 1024, 43, 16, 2, false⟩,
   ⟨5497, 5505, 1024, 43, 15, 1, false⟩, ⟨5505, 5513, 1024, 43, 15, 1, false⟩,
   ⟨5513, 5521, 1024, 43, 14, 1, false⟩, ⟨5521, 5529, 1024, 43, 14, 1, false⟩,
   ⟨5529, 5537, 1024, 43, 13, 1, false⟩, ⟨5537, 5545, 1024, 43, 13, 1, false⟩,
   ⟨5545, 5553, 1024, 43, 13, 1, false⟩, ⟨5553, 5561, 1024, 43, 13, 1, false⟩,
   ⟨5561, 5577, 1024, 43, 16, 1, false⟩, ⟨5577, 5593, 1024, 43, 14, 1, false⟩,
   ⟨5593, 5609, 1024, 43, 14, 1, false⟩, ⟨5609, 5625, 1024, 43, 13, 1, false⟩,
   ⟨5625, 5641, 1024, 43, 13, 1, false⟩, ⟨5641, 5657, 1024, 43, 13, 1, false⟩,
   ⟨5657, 5673, 1024, 43, 13, 1, false⟩, ⟨5673, 5689, 1024, 43, 13, 1, false⟩,
   ⟨5689, 5705, 1024, 43, 13, 1, false⟩, ⟨5705, 5721, 1024, 43, 13, 1, false⟩,
   ⟨5721, 5737, 1024, 43, 12, 1, false⟩, ⟨5737, 5753, 1024, 43, 12, 1, false⟩,
   ⟨5753, 5769, 1024, 43, 12, 1, false⟩, ⟨5769, 5785, 1024, 43, 12, 1, false⟩,
   ⟨5785, 5801, 1024, 43, 12, 1, false⟩, ⟨5801, 5817, 1024, 43, 12, 1, false⟩,
   ⟨5817, 5833, 1024, 43, 12, 1, false⟩, ⟨5833, 5849, 1024, 43, 12, 1, false⟩,
   ⟨5849, 5865, 1024, 43, 12, 1, false⟩, ⟨5865, 5881, 1024, 43, 12, 1, false⟩,
   ⟨5881, 5897, 1024, 43, 11, 1, false⟩, ⟨5897, 5913, 1024, 43, 11, 1, false⟩,
   ⟨5913, 5929, 1024, 43, 11, 1, false⟩, ⟨5929, 5945, 1024, 43, 11, 1, false⟩,
   ⟨5945, 5961, 1024, 43, 11, 1, false⟩, ⟨5961, 5977, 1024, 43, 11, 1, false⟩,
   ⟨5977, 5993, 1024, 43, 11, 1, false⟩, ⟨5993, 6009, 1024, 43, 11, 1, false⟩,
   ⟨6009, 6025, 1024, 43, 11, 1, false⟩, ⟨6025, 6041, 1024, 43, 11, 1, false⟩,
   ⟨6041, 6057, 1024, 43, 11, 1, false⟩, ⟨6057, 6089, 1024, 43, 15, 1, false⟩,
   ⟨6089, 6121, 1024, 43, 13, 1, false⟩, ⟨6121, 6153, 1024, 43, 13, 1, false⟩,
   ⟨6153, 6185, 1024, 42, 13, 1, false⟩, ⟨6185, 6217, 1024, 42, 13, 1, false⟩,
   ⟨6217, 6249, 1024, 42, 13, 1, false⟩, ⟨6249, 6281, 1024, 42, 12, 1, false⟩,
   ⟨6281, 6313, 1024, 42, 12, 1, false⟩, ⟨6313, 6345, 1024, 42, 12, 1, false⟩,
   ⟨6345, 6377, 1024, 42, 12, 1, false⟩, ⟨6377, 6409, 1024, 42, 12, 1, false⟩,
   ⟨6409, 6441, 1024, 42, 12, 1, false⟩, ⟨6441, 6473, 1024, 42, 11, 1, false⟩,
   ⟨6473, 6505, 1024, 42, 11, 1, false⟩, ⟨6505, 6537, 1024, 42, 11, 1, false⟩,
   ⟨6537, 6569, 1024, 42, 11, 1, false⟩, ⟨6569, 6601, 1024, 42, 11, 1, false⟩]
def pcp047_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨6601, 6633, 1024, 42, 11, 1, false⟩, ⟨6633, 6665, 1024, 42, 11, 1, false⟩,
   ⟨6665, 6697, 1024, 42, 11, 1, false⟩, ⟨6697, 6729, 1024, 42, 11, 1, false⟩,
   ⟨6729, 6761, 1024, 42, 11, 1, false⟩, ⟨6761, 6793, 1024, 42, 11, 1, false⟩,
   ⟨6793, 6825, 1024, 42, 11, 1, false⟩, ⟨6825, 6857, 1024, 42, 11, 1, false⟩,
   ⟨6857, 6889, 1024, 42, 11, 1, false⟩, ⟨6889, 6921, 1024, 42, 11, 1, false⟩,
   ⟨6921, 6953, 1024, 42, 11, 1, false⟩, ⟨6953, 6985, 1024, 42, 11, 1, false⟩,
   ⟨6985, 7017, 1024, 42, 11, 1, false⟩, ⟨7017, 7049, 1024, 42, 10, 1, false⟩,
   ⟨7049, 7081, 1024, 42, 10, 1, false⟩, ⟨7081, 7113, 1024, 42, 10, 1, false⟩,
   ⟨7113, 7145, 1024, 42, 10, 1, false⟩, ⟨7145, 7177, 1024, 42, 10, 1, false⟩,
   ⟨7177, 7209, 1024, 41, 10, 1, false⟩, ⟨7209, 7241, 1024, 41, 10, 1, false⟩,
   ⟨7241, 7273, 1024, 41, 10, 1, false⟩, ⟨7273, 7305, 1024, 41, 10, 1, false⟩,
   ⟨7305, 7337, 1024, 41, 10, 1, false⟩, ⟨7337, 7369, 1024, 41, 9, 1, false⟩,
   ⟨7369, 7401, 1024, 41, 9, 1, false⟩, ⟨7401, 7433, 1024, 41, 9, 1, false⟩,
   ⟨7433, 7465, 1024, 41, 9, 1, false⟩, ⟨7465, 7497, 1024, 41, 9, 1, false⟩,
   ⟨7497, 7529, 1024, 41, 9, 1, false⟩, ⟨7529, 7561, 1024, 41, 9, 1, false⟩,
   ⟨7561, 7593, 1024, 41, 9, 1, false⟩, ⟨7593, 7625, 1024, 41, 9, 1, false⟩,
   ⟨7625, 7657, 1024, 41, 9, 1, false⟩, ⟨7657, 7721, 1024, 41, 13, 1, false⟩,
   ⟨7721, 7785, 1024, 41, 11, 1, false⟩, ⟨7785, 7849, 1024, 41, 11, 1, false⟩,
   ⟨7849, 7913, 1024, 41, 10, 1, false⟩, ⟨7913, 7977, 1024, 41, 10, 1, false⟩,
   ⟨7977, 8041, 1024, 41, 9, 1, false⟩, ⟨8041, 8105, 1024, 41, 9, 1, false⟩,
   ⟨8105, 8169, 1024, 41, 9, 1, false⟩, ⟨8169, 8233, 1024, 41, 9, 1, false⟩,
   ⟨8233, 8297, 1024, 40, 9, 1, false⟩, ⟨8297, 8361, 1024, 40, 9, 1, false⟩,
   ⟨8361, 8425, 1024, 40, 9, 1, false⟩, ⟨8425, 8489, 1024, 40, 8, 1, false⟩,
   ⟨8489, 8553, 1024, 40, 8, 1, false⟩, ⟨8553, 8617, 1024, 40, 8, 1, false⟩,
   ⟨8617, 8681, 1024, 40, 8, 1, false⟩, ⟨8681, 8745, 1024, 40, 8, 1, false⟩,
   ⟨8745, 8809, 1024, 40, 8, 1, false⟩, ⟨8809, 8873, 1024, 40, 7, 1, false⟩,
   ⟨8873, 8937, 1024, 40, 7, 1, false⟩, ⟨8937, 9001, 1024, 40, 7, 1, false⟩,
   ⟨9001, 9065, 1024, 40, 7, 1, false⟩, ⟨9065, 9193, 1024, 40, 11, 1, false⟩,
   ⟨9193, 9321, 1024, 40, 9, 1, false⟩, ⟨9321, 9449, 1024, 39, 9, 1, false⟩,
   ⟨9449, 9577, 1024, 39, 8, 1, false⟩, ⟨9577, 9705, 1024, 39, 8, 1, false⟩]
def pcp047_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨9705, 9833, 1024, 39, 7, 1, false⟩, ⟨9833, 9961, 1024, 39, 7, 1, false⟩,
   ⟨9961, 10089, 1024, 39, 7, 1, false⟩, ⟨10089, 10217, 1024, 39, 7, 1, false⟩,
   ⟨10217, 10345, 1024, 39, 7, 1, false⟩, ⟨10345, 10473, 1024, 38, 7, 1, false⟩,
   ⟨10473, 10601, 1024, 38, 7, 1, false⟩, ⟨10601, 10729, 1024, 38, 6, 1, false⟩,
   ⟨10729, 10857, 1024, 38, 6, 1, false⟩, ⟨10857, 10985, 1024, 38, 6, 1, false⟩,
   ⟨10985, 11113, 1024, 38, 6, 1, false⟩, ⟨11113, 11241, 1024, 38, 6, 1, false⟩,
   ⟨11241, 11369, 1024, 38, 6, 1, false⟩, ⟨11369, 11497, 1024, 37, 6, 1, false⟩,
   ⟨11497, 11753, 1024, 37, 9, 1, false⟩, ⟨11753, 12009, 1024, 37, 7, 1, false⟩,
   ⟨12009, 12265, 1024, 37, 7, 1, false⟩, ⟨12265, 12521, 1024, 37, 7, 1, false⟩,
   ⟨12521, 12777, 1024, 36, 6, 1, false⟩, ⟨12777, 13033, 1024, 36, 6, 1, false⟩,
   ⟨13033, 13289, 1024, 36, 6, 1, false⟩, ⟨13289, 13545, 1024, 36, 5, 1, false⟩,
   ⟨13545, 13801, 1024, 35, 5, 1, false⟩, ⟨13801, 14057, 1024, 35, 5, 1, false⟩,
   ⟨14057, 14313, 1024, 35, 5, 1, false⟩, ⟨14313, 14569, 1024, 35, 5, 1, false⟩,
   ⟨14569, 14825, 1024, 34, 5, 1, false⟩, ⟨14825, 15081, 1024, 34, 5, 1, false⟩,
   ⟨15081, 15337, 1024, 34, 5, 1, false⟩, ⟨15337, 15593, 1024, 34, 5, 1, false⟩,
   ⟨15593, 15849, 1024, 33, 5, 1, false⟩, ⟨15849, 16105, 1024, 33, 5, 1, false⟩,
   ⟨16105, 16617, 1024, 33, 7, 1, false⟩, ⟨16617, 17129, 1024, 32, 6, 1, false⟩,
   ⟨17129, 17641, 1024, 32, 6, 1, false⟩, ⟨17641, 18153, 1024, 31, 5, 1, false⟩,
   ⟨18153, 18665, 1024, 31, 5, 1, false⟩, ⟨18665, 19177, 1024, 30, 5, 1, false⟩,
   ⟨19177, 19689, 1024, 30, 5, 1, false⟩, ⟨19689, 20201, 1024, 29, 7, 0, false⟩,
   ⟨20201, 20713, 1024, 29, 6, 0, false⟩, ⟨20713, 21225, 1024, 28, 5, 0, false⟩,
   ⟨21225, 21737, 1024, 28, 5, 0, false⟩, ⟨21737, 22249, 1024, 27, 5, 0, false⟩,
   ⟨22249, 22761, 1024, 27, 5, 0, false⟩, ⟨22761, 23273, 1024, 26, 5, 0, false⟩,
   ⟨23273, 23785, 1024, 26, 5, 0, false⟩, ⟨23785, 24297, 1024, 25, 4, 0, false⟩,
   ⟨24297, 24809, 1024, 25, 4, 0, false⟩, ⟨24809, 25833, 1024, 24, 7, 1, false⟩,
   ⟨25833, 26857, 1024, 23, 6, 1, false⟩, ⟨26857, 27881, 1024, 22, 6, 0, false⟩,
   ⟨27881, 28905, 1024, 21, 5, 0, false⟩, ⟨28905, 29929, 1024, 20, 5, 0, false⟩,
   ⟨29929, 30953, 1024, 19, 5, 0, false⟩, ⟨30953, 31977, 1024, 18, 5, 0, false⟩,
   ⟨31977, 33001, 1024, 17, 5, 0, false⟩, ⟨33001, 34025, 1024, 16, 5, 0, false⟩,
   ⟨34025, 35049, 1024, 15, 4, 0, false⟩, ⟨35049, 36073, 1024, 14, 4, 0, false⟩]
def pcp047_od2_s1_boxes_c3 : List OddFastBox :=
  [⟨36073, 37097, 1024, 13, 4, 0, false⟩, ⟨37097, 38121, 1024, 12, 4, 0, false⟩,
   ⟨38121, 39145, 1024, 11, 4, 0, false⟩, ⟨39145, 40169, 1024, 10, 4, 0, false⟩,
   ⟨40169, 41193, 1024, 9, 4, 0, false⟩, ⟨41193, 43241, 1024, 8, 6, 1, false⟩,
   ⟨43241, 45289, 1024, 6, 5, 0, false⟩, ⟨90578, 94441, 2048, 4, 4, 0, false⟩,
   ⟨94441, 98304, 2048, 2, 2, 0, false⟩]
def pcp047_od2_s1_boxes : List OddFastBox :=
  pcp047_od2_s1_boxes_c0 ++ pcp047_od2_s1_boxes_c1 ++ pcp047_od2_s1_boxes_c2 ++
  pcp047_od2_s1_boxes_c3
private theorem pcp047_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      6601 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      5479 1024 (pcp047_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_59 <|
  hr
private theorem pcp047_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      9705 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      6601 1024 (pcp047_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_119 <|
  hr
private theorem pcp047_od2_s1_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      36073 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      9705 1024 (pcp047_od2_s1_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_179 <|
  hr
private theorem pcp047_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      36073 1024 pcp047_od2_s1_boxes_c3 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_180 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_181 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_182 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_183 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_184 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_185 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_186 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_187 <|
  checkOddSegFast_cons (by decide) (by decide) pcp047_od2_s1_188 <|
  checkOddSegFast_nil (by decide)
theorem pcp047_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp047_pPos pcp047_pNeg pcp047_pPosCol pcp047_pNegCol
      10340 10368 27765 27830 20000 2 48 1 98304 2048
      5479 1024 pcp047_od2_s1_boxes = true :=
  pcp047_od2_s1_ok_s0 <|
  pcp047_od2_s1_ok_s1 <|
  pcp047_od2_s1_ok_s2 <|
  pcp047_od2_s1_ok_last

theorem pcp047_od2_s1 :
    OnRect 10340 10368 27765 27830 20000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp047_alpha 48 1 2
        5479 1024 98304 2048) :=
  pcp047_oddSeg 2 5479 1024 (by decide) 98304 2048 (by decide)
    pcp047_od2_s1_boxes rfl pcp047_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
