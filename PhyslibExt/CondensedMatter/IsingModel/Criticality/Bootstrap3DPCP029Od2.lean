/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP029Core

/-!
# Parent Odd Continuum Chunk 2 for `[103/200,517/1000]x[1093/800,549/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp029_od2_s0_0 :
    pcp029_odBoxOk 2
      ⟨24, 25, 8, 45, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_1 :
    pcp029_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_2 :
    pcp029_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_3 :
    pcp029_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_4 :
    pcp029_odBoxOk 2
      ⟨53, 54, 16, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_5 :
    pcp029_odBoxOk 2
      ⟨108, 109, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_6 :
    pcp029_odBoxOk 2
      ⟨109, 110, 32, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_7 :
    pcp029_odBoxOk 2
      ⟨220, 221, 64, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_8 :
    pcp029_odBoxOk 2
      ⟨442, 443, 128, 45, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_9 :
    pcp029_odBoxOk 2
      ⟨886, 887, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp029_od2_s0_10 :
    pcp029_odBoxOk 2
      ⟨3548, 3549, 1024, 51, 16, 4, true⟩ = true := by
  decide +kernel
def pcp029_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 12, 4, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 16, 1, true⟩, ⟨108, 109, 32, 45, 12, 1, true⟩,
   ⟨109, 110, 32, 45, 14, 1, true⟩, ⟨220, 221, 64, 45, 14, 1, true⟩,
   ⟨442, 443, 128, 45, 16, 1, true⟩, ⟨886, 887, 256, 51, 15, 4, true⟩,
   ⟨3548, 3549, 1024, 51, 16, 4, true⟩]
theorem pcp029_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 2 48 1 3549 1024 24 8 pcp029_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s0_10 <|
  checkOddSegFast_nil (by decide)

theorem pcp029_od2_s0 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 2
        24 8 3549 1024) :=
  pcp029_oddSeg 2 24 8 (by decide) 3549 1024 (by decide)
    pcp029_od2_s0_boxes rfl pcp029_od2_s0_ok

theorem pcp029_od2_s1_0 :
    pcp029_odBoxOk 2
      ⟨5565, 5567, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_1 :
    pcp029_odBoxOk 2
      ⟨5567, 5571, 1024, 49, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_2 :
    pcp029_odBoxOk 2
      ⟨5571, 5579, 1024, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_3 :
    pcp029_odBoxOk 2
      ⟨5579, 5587, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_4 :
    pcp029_odBoxOk 2
      ⟨5587, 5603, 1024, 43, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_5 :
    pcp029_odBoxOk 2
      ⟨5603, 5619, 1024, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_6 :
    pcp029_odBoxOk 2
      ⟨5619, 5635, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_7 :
    pcp029_odBoxOk 2
      ⟨5635, 5651, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_8 :
    pcp029_odBoxOk 2
      ⟨5651, 5667, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_9 :
    pcp029_odBoxOk 2
      ⟨5667, 5683, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_10 :
    pcp029_odBoxOk 2
      ⟨5683, 5699, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_11 :
    pcp029_odBoxOk 2
      ⟨5699, 5715, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_12 :
    pcp029_odBoxOk 2
      ⟨5715, 5731, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_13 :
    pcp029_odBoxOk 2
      ⟨5731, 5747, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_14 :
    pcp029_odBoxOk 2
      ⟨5747, 5763, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_15 :
    pcp029_odBoxOk 2
      ⟨5763, 5779, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_16 :
    pcp029_odBoxOk 2
      ⟨5779, 5795, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_17 :
    pcp029_odBoxOk 2
      ⟨5795, 5811, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_18 :
    pcp029_odBoxOk 2
      ⟨5811, 5843, 1024, 43, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_19 :
    pcp029_odBoxOk 2
      ⟨5843, 5875, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_20 :
    pcp029_odBoxOk 2
      ⟨5875, 5907, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_21 :
    pcp029_odBoxOk 2
      ⟨5907, 5939, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_22 :
    pcp029_odBoxOk 2
      ⟨5939, 5971, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_23 :
    pcp029_odBoxOk 2
      ⟨5971, 6003, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_24 :
    pcp029_odBoxOk 2
      ⟨6003, 6035, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_25 :
    pcp029_odBoxOk 2
      ⟨6035, 6067, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_26 :
    pcp029_odBoxOk 2
      ⟨6067, 6099, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_27 :
    pcp029_odBoxOk 2
      ⟨6099, 6131, 1024, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_28 :
    pcp029_odBoxOk 2
      ⟨6131, 6163, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_29 :
    pcp029_odBoxOk 2
      ⟨6163, 6195, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_30 :
    pcp029_odBoxOk 2
      ⟨6195, 6227, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_31 :
    pcp029_odBoxOk 2
      ⟨6227, 6259, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_32 :
    pcp029_odBoxOk 2
      ⟨6259, 6291, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_33 :
    pcp029_odBoxOk 2
      ⟨6291, 6323, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_34 :
    pcp029_odBoxOk 2
      ⟨6323, 6355, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_35 :
    pcp029_odBoxOk 2
      ⟨6355, 6387, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_36 :
    pcp029_odBoxOk 2
      ⟨6387, 6419, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_37 :
    pcp029_odBoxOk 2
      ⟨6419, 6451, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_38 :
    pcp029_odBoxOk 2
      ⟨6451, 6483, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_39 :
    pcp029_odBoxOk 2
      ⟨6483, 6515, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_40 :
    pcp029_odBoxOk 2
      ⟨6515, 6547, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_41 :
    pcp029_odBoxOk 2
      ⟨6547, 6579, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_42 :
    pcp029_odBoxOk 2
      ⟨6579, 6611, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_43 :
    pcp029_odBoxOk 2
      ⟨6611, 6643, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_44 :
    pcp029_odBoxOk 2
      ⟨6643, 6675, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_45 :
    pcp029_odBoxOk 2
      ⟨6675, 6707, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_46 :
    pcp029_odBoxOk 2
      ⟨6707, 6739, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_47 :
    pcp029_odBoxOk 2
      ⟨6739, 6771, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_48 :
    pcp029_odBoxOk 2
      ⟨6771, 6803, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_49 :
    pcp029_odBoxOk 2
      ⟨6803, 6835, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_50 :
    pcp029_odBoxOk 2
      ⟨6835, 6867, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_51 :
    pcp029_odBoxOk 2
      ⟨6867, 6899, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_52 :
    pcp029_odBoxOk 2
      ⟨6899, 6931, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_53 :
    pcp029_odBoxOk 2
      ⟨6931, 6963, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_54 :
    pcp029_odBoxOk 2
      ⟨6963, 6995, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_55 :
    pcp029_odBoxOk 2
      ⟨6995, 7027, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_56 :
    pcp029_odBoxOk 2
      ⟨7027, 7059, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_57 :
    pcp029_odBoxOk 2
      ⟨7059, 7091, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_58 :
    pcp029_odBoxOk 2
      ⟨7091, 7123, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_59 :
    pcp029_odBoxOk 2
      ⟨7123, 7155, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_60 :
    pcp029_odBoxOk 2
      ⟨7155, 7187, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_61 :
    pcp029_odBoxOk 2
      ⟨7187, 7219, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_62 :
    pcp029_odBoxOk 2
      ⟨7219, 7251, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_63 :
    pcp029_odBoxOk 2
      ⟨7251, 7283, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_64 :
    pcp029_odBoxOk 2
      ⟨7283, 7315, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_65 :
    pcp029_odBoxOk 2
      ⟨7315, 7347, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_66 :
    pcp029_odBoxOk 2
      ⟨7347, 7379, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_67 :
    pcp029_odBoxOk 2
      ⟨7379, 7443, 1024, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_68 :
    pcp029_odBoxOk 2
      ⟨7443, 7507, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_69 :
    pcp029_odBoxOk 2
      ⟨7507, 7571, 1024, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_70 :
    pcp029_odBoxOk 2
      ⟨7571, 7635, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_71 :
    pcp029_odBoxOk 2
      ⟨7635, 7699, 1024, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_72 :
    pcp029_odBoxOk 2
      ⟨7699, 7763, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_73 :
    pcp029_odBoxOk 2
      ⟨7763, 7827, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_74 :
    pcp029_odBoxOk 2
      ⟨7827, 7891, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_75 :
    pcp029_odBoxOk 2
      ⟨7891, 7955, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_76 :
    pcp029_odBoxOk 2
      ⟨7955, 8019, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_77 :
    pcp029_odBoxOk 2
      ⟨8019, 8083, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_78 :
    pcp029_odBoxOk 2
      ⟨8083, 8147, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_79 :
    pcp029_odBoxOk 2
      ⟨8147, 8211, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_80 :
    pcp029_odBoxOk 2
      ⟨8211, 8275, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_81 :
    pcp029_odBoxOk 2
      ⟨8275, 8339, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_82 :
    pcp029_odBoxOk 2
      ⟨8339, 8403, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_83 :
    pcp029_odBoxOk 2
      ⟨8403, 8467, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_84 :
    pcp029_odBoxOk 2
      ⟨8467, 8531, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_85 :
    pcp029_odBoxOk 2
      ⟨8531, 8595, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_86 :
    pcp029_odBoxOk 2
      ⟨8595, 8659, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_87 :
    pcp029_odBoxOk 2
      ⟨8659, 8723, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_88 :
    pcp029_odBoxOk 2
      ⟨8723, 8851, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_89 :
    pcp029_odBoxOk 2
      ⟨8851, 8979, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_90 :
    pcp029_odBoxOk 2
      ⟨8979, 9107, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_91 :
    pcp029_odBoxOk 2
      ⟨9107, 9235, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_92 :
    pcp029_odBoxOk 2
      ⟨9235, 9363, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_93 :
    pcp029_odBoxOk 2
      ⟨9363, 9491, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_94 :
    pcp029_odBoxOk 2
      ⟨9491, 9619, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_95 :
    pcp029_odBoxOk 2
      ⟨9619, 9747, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_96 :
    pcp029_odBoxOk 2
      ⟨9747, 9875, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_97 :
    pcp029_odBoxOk 2
      ⟨9875, 10003, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_98 :
    pcp029_odBoxOk 2
      ⟨10003, 10131, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_99 :
    pcp029_odBoxOk 2
      ⟨10131, 10259, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_100 :
    pcp029_odBoxOk 2
      ⟨10259, 10387, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_101 :
    pcp029_odBoxOk 2
      ⟨10387, 10515, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_102 :
    pcp029_odBoxOk 2
      ⟨10515, 10643, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_103 :
    pcp029_odBoxOk 2
      ⟨10643, 10771, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_104 :
    pcp029_odBoxOk 2
      ⟨10771, 10899, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_105 :
    pcp029_odBoxOk 2
      ⟨10899, 11027, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_106 :
    pcp029_odBoxOk 2
      ⟨11027, 11155, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_107 :
    pcp029_odBoxOk 2
      ⟨11155, 11283, 1024, 38, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_108 :
    pcp029_odBoxOk 2
      ⟨11283, 11539, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_109 :
    pcp029_odBoxOk 2
      ⟨11539, 11795, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_110 :
    pcp029_odBoxOk 2
      ⟨11795, 12051, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_111 :
    pcp029_odBoxOk 2
      ⟨12051, 12307, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_112 :
    pcp029_odBoxOk 2
      ⟨12307, 12563, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_113 :
    pcp029_odBoxOk 2
      ⟨12563, 12819, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_114 :
    pcp029_odBoxOk 2
      ⟨12819, 13075, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_115 :
    pcp029_odBoxOk 2
      ⟨13075, 13331, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_116 :
    pcp029_odBoxOk 2
      ⟨13331, 13587, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_117 :
    pcp029_odBoxOk 2
      ⟨13587, 13843, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_118 :
    pcp029_odBoxOk 2
      ⟨13843, 14099, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_119 :
    pcp029_odBoxOk 2
      ⟨14099, 14355, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_120 :
    pcp029_odBoxOk 2
      ⟨14355, 14611, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_121 :
    pcp029_odBoxOk 2
      ⟨14611, 14867, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_122 :
    pcp029_odBoxOk 2
      ⟨14867, 15123, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_123 :
    pcp029_odBoxOk 2
      ⟨15123, 15379, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_124 :
    pcp029_odBoxOk 2
      ⟨15379, 15635, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_125 :
    pcp029_odBoxOk 2
      ⟨15635, 15891, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_126 :
    pcp029_odBoxOk 2
      ⟨15891, 16147, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_127 :
    pcp029_odBoxOk 2
      ⟨16147, 16403, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_128 :
    pcp029_odBoxOk 2
      ⟨16403, 16915, 1024, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_129 :
    pcp029_odBoxOk 2
      ⟨16915, 17427, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_130 :
    pcp029_odBoxOk 2
      ⟨17427, 17939, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_131 :
    pcp029_odBoxOk 2
      ⟨17939, 18451, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_132 :
    pcp029_odBoxOk 2
      ⟨18451, 18963, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_133 :
    pcp029_odBoxOk 2
      ⟨18963, 19475, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_134 :
    pcp029_odBoxOk 2
      ⟨19475, 19987, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_135 :
    pcp029_odBoxOk 2
      ⟨19987, 20499, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_136 :
    pcp029_odBoxOk 2
      ⟨20499, 21011, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_137 :
    pcp029_odBoxOk 2
      ⟨21011, 21523, 1024, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_138 :
    pcp029_odBoxOk 2
      ⟨21523, 22035, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_139 :
    pcp029_odBoxOk 2
      ⟨22035, 22547, 1024, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_140 :
    pcp029_odBoxOk 2
      ⟨22547, 23059, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_141 :
    pcp029_odBoxOk 2
      ⟨23059, 23571, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_142 :
    pcp029_odBoxOk 2
      ⟨23571, 24083, 1024, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_143 :
    pcp029_odBoxOk 2
      ⟨24083, 24595, 1024, 25, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_144 :
    pcp029_odBoxOk 2
      ⟨24595, 25107, 1024, 24, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_145 :
    pcp029_odBoxOk 2
      ⟨25107, 25619, 1024, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_146 :
    pcp029_odBoxOk 2
      ⟨25619, 26131, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_147 :
    pcp029_odBoxOk 2
      ⟨26131, 26643, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_148 :
    pcp029_odBoxOk 2
      ⟨26643, 27667, 1024, 22, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_149 :
    pcp029_odBoxOk 2
      ⟨27667, 28691, 1024, 21, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_150 :
    pcp029_odBoxOk 2
      ⟨28691, 29715, 1024, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_151 :
    pcp029_odBoxOk 2
      ⟨29715, 30739, 1024, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_152 :
    pcp029_odBoxOk 2
      ⟨30739, 31763, 1024, 18, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_153 :
    pcp029_odBoxOk 2
      ⟨31763, 32787, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_154 :
    pcp029_odBoxOk 2
      ⟨32787, 33811, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_155 :
    pcp029_odBoxOk 2
      ⟨33811, 34835, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_156 :
    pcp029_odBoxOk 2
      ⟨34835, 35859, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_157 :
    pcp029_odBoxOk 2
      ⟨35859, 36883, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_158 :
    pcp029_odBoxOk 2
      ⟨36883, 37907, 1024, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_159 :
    pcp029_odBoxOk 2
      ⟨37907, 38931, 1024, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_160 :
    pcp029_odBoxOk 2
      ⟨38931, 39955, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_161 :
    pcp029_odBoxOk 2
      ⟨39955, 40979, 1024, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_162 :
    pcp029_odBoxOk 2
      ⟨40979, 42003, 1024, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_163 :
    pcp029_odBoxOk 2
      ⟨42003, 43027, 1024, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_164 :
    pcp029_odBoxOk 2
      ⟨43027, 44051, 1024, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_165 :
    pcp029_odBoxOk 2
      ⟨44051, 45075, 1024, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_166 :
    pcp029_odBoxOk 2
      ⟨45075, 47123, 1024, 4, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp029_od2_s1_167 :
    pcp029_odBoxOk 2
      ⟨47123, 49152, 1024, 2, 2, 1, false⟩ = true := by
  decide +kernel
def pcp029_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨5565, 5567, 1024, 49, 15, 1, false⟩, ⟨5567, 5571, 1024, 49, 15, 1, false⟩,
   ⟨5571, 5579, 1024, 43, 15, 1, false⟩, ⟨5579, 5587, 1024, 43, 14, 1, false⟩,
   ⟨5587, 5603, 1024, 43, 16, 2, false⟩, ⟨5603, 5619, 1024, 43, 14, 1, false⟩,
   ⟨5619, 5635, 1024, 43, 13, 1, false⟩, ⟨5635, 5651, 1024, 43, 13, 1, false⟩,
   ⟨5651, 5667, 1024, 43, 13, 1, false⟩, ⟨5667, 5683, 1024, 43, 12, 1, false⟩,
   ⟨5683, 5699, 1024, 43, 12, 1, false⟩, ⟨5699, 5715, 1024, 43, 12, 1, false⟩,
   ⟨5715, 5731, 1024, 43, 12, 1, false⟩, ⟨5731, 5747, 1024, 43, 12, 1, false⟩,
   ⟨5747, 5763, 1024, 43, 12, 1, false⟩, ⟨5763, 5779, 1024, 43, 12, 1, false⟩,
   ⟨5779, 5795, 1024, 43, 11, 1, false⟩, ⟨5795, 5811, 1024, 43, 11, 1, false⟩,
   ⟨5811, 5843, 1024, 43, 14, 2, false⟩, ⟨5843, 5875, 1024, 43, 13, 1, false⟩,
   ⟨5875, 5907, 1024, 43, 13, 1, false⟩, ⟨5907, 5939, 1024, 43, 13, 1, false⟩,
   ⟨5939, 5971, 1024, 43, 12, 1, false⟩, ⟨5971, 6003, 1024, 43, 12, 1, false⟩,
   ⟨6003, 6035, 1024, 43, 12, 1, false⟩, ⟨6035, 6067, 1024, 43, 12, 1, false⟩,
   ⟨6067, 6099, 1024, 43, 12, 1, false⟩, ⟨6099, 6131, 1024, 43, 12, 1, false⟩,
   ⟨6131, 6163, 1024, 43, 11, 1, false⟩, ⟨6163, 6195, 1024, 42, 11, 1, false⟩,
   ⟨6195, 6227, 1024, 42, 11, 1, false⟩, ⟨6227, 6259, 1024, 42, 11, 1, false⟩,
   ⟨6259, 6291, 1024, 42, 11, 1, false⟩, ⟨6291, 6323, 1024, 42, 11, 1, false⟩,
   ⟨6323, 6355, 1024, 42, 11, 1, false⟩, ⟨6355, 6387, 1024, 42, 11, 1, false⟩,
   ⟨6387, 6419, 1024, 42, 11, 1, false⟩, ⟨6419, 6451, 1024, 42, 11, 1, false⟩,
   ⟨6451, 6483, 1024, 42, 11, 1, false⟩, ⟨6483, 6515, 1024, 42, 11, 1, false⟩,
   ⟨6515, 6547, 1024, 42, 11, 1, false⟩, ⟨6547, 6579, 1024, 42, 11, 1, false⟩,
   ⟨6579, 6611, 1024, 42, 11, 1, false⟩, ⟨6611, 6643, 1024, 42, 11, 1, false⟩,
   ⟨6643, 6675, 1024, 42, 11, 1, false⟩, ⟨6675, 6707, 1024, 42, 11, 1, false⟩,
   ⟨6707, 6739, 1024, 42, 11, 1, false⟩, ⟨6739, 6771, 1024, 42, 11, 1, false⟩,
   ⟨6771, 6803, 1024, 42, 11, 1, false⟩, ⟨6803, 6835, 1024, 42, 10, 1, false⟩,
   ⟨6835, 6867, 1024, 42, 10, 1, false⟩, ⟨6867, 6899, 1024, 42, 10, 1, false⟩,
   ⟨6899, 6931, 1024, 42, 10, 1, false⟩, ⟨6931, 6963, 1024, 42, 10, 1, false⟩,
   ⟨6963, 6995, 1024, 42, 10, 1, false⟩, ⟨6995, 7027, 1024, 42, 10, 1, false⟩,
   ⟨7027, 7059, 1024, 42, 10, 1, false⟩, ⟨7059, 7091, 1024, 42, 10, 1, false⟩,
   ⟨7091, 7123, 1024, 42, 10, 1, false⟩, ⟨7123, 7155, 1024, 42, 9, 1, false⟩]
def pcp029_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨7155, 7187, 1024, 42, 9, 1, false⟩, ⟨7187, 7219, 1024, 41, 9, 1, false⟩,
   ⟨7219, 7251, 1024, 41, 9, 1, false⟩, ⟨7251, 7283, 1024, 41, 9, 1, false⟩,
   ⟨7283, 7315, 1024, 41, 9, 1, false⟩, ⟨7315, 7347, 1024, 41, 9, 1, false⟩,
   ⟨7347, 7379, 1024, 41, 9, 1, false⟩, ⟨7379, 7443, 1024, 41, 13, 1, false⟩,
   ⟨7443, 7507, 1024, 41, 11, 1, false⟩, ⟨7507, 7571, 1024, 41, 11, 1, false⟩,
   ⟨7571, 7635, 1024, 41, 10, 1, false⟩, ⟨7635, 7699, 1024, 41, 10, 1, false⟩,
   ⟨7699, 7763, 1024, 41, 9, 1, false⟩, ⟨7763, 7827, 1024, 41, 9, 1, false⟩,
   ⟨7827, 7891, 1024, 41, 9, 1, false⟩, ⟨7891, 7955, 1024, 41, 9, 1, false⟩,
   ⟨7955, 8019, 1024, 41, 9, 1, false⟩, ⟨8019, 8083, 1024, 41, 9, 1, false⟩,
   ⟨8083, 8147, 1024, 41, 9, 1, false⟩, ⟨8147, 8211, 1024, 41, 8, 1, false⟩,
   ⟨8211, 8275, 1024, 40, 8, 1, false⟩, ⟨8275, 8339, 1024, 40, 8, 1, false⟩,
   ⟨8339, 8403, 1024, 40, 8, 1, false⟩, ⟨8403, 8467, 1024, 40, 7, 1, false⟩,
   ⟨8467, 8531, 1024, 40, 7, 1, false⟩, ⟨8531, 8595, 1024, 40, 7, 1, false⟩,
   ⟨8595, 8659, 1024, 40, 7, 1, false⟩, ⟨8659, 8723, 1024, 40, 7, 1, false⟩,
   ⟨8723, 8851, 1024, 40, 11, 1, false⟩, ⟨8851, 8979, 1024, 40, 9, 1, false⟩,
   ⟨8979, 9107, 1024, 40, 9, 1, false⟩, ⟨9107, 9235, 1024, 40, 8, 1, false⟩,
   ⟨9235, 9363, 1024, 39, 8, 1, false⟩, ⟨9363, 9491, 1024, 39, 7, 1, false⟩,
   ⟨9491, 9619, 1024, 39, 7, 1, false⟩, ⟨9619, 9747, 1024, 39, 7, 1, false⟩,
   ⟨9747, 9875, 1024, 39, 7, 1, false⟩, ⟨9875, 10003, 1024, 39, 7, 1, false⟩,
   ⟨10003, 10131, 1024, 39, 7, 1, false⟩, ⟨10131, 10259, 1024, 39, 7, 1, false⟩,
   ⟨10259, 10387, 1024, 38, 7, 1, false⟩, ⟨10387, 10515, 1024, 38, 6, 1, false⟩,
   ⟨10515, 10643, 1024, 38, 6, 1, false⟩, ⟨10643, 10771, 1024, 38, 6, 1, false⟩,
   ⟨10771, 10899, 1024, 38, 6, 1, false⟩, ⟨10899, 11027, 1024, 38, 6, 1, false⟩,
   ⟨11027, 11155, 1024, 38, 5, 1, false⟩, ⟨11155, 11283, 1024, 38, 5, 1, false⟩,
   ⟨11283, 11539, 1024, 37, 8, 1, false⟩, ⟨11539, 11795, 1024, 37, 7, 1, false⟩,
   ⟨11795, 12051, 1024, 37, 7, 1, false⟩, ⟨12051, 12307, 1024, 37, 7, 1, false⟩,
   ⟨12307, 12563, 1024, 36, 6, 1, false⟩, ⟨12563, 12819, 1024, 36, 6, 1, false⟩,
   ⟨12819, 13075, 1024, 36, 6, 1, false⟩, ⟨13075, 13331, 1024, 36, 5, 1, false⟩,
   ⟨13331, 13587, 1024, 35, 5, 1, false⟩, ⟨13587, 13843, 1024, 35, 5, 1, false⟩,
   ⟨13843, 14099, 1024, 35, 5, 1, false⟩, ⟨14099, 14355, 1024, 35, 5, 1, false⟩]
def pcp029_od2_s1_boxes_c2 : List OddFastBox :=
  [⟨14355, 14611, 1024, 34, 5, 1, false⟩, ⟨14611, 14867, 1024, 34, 5, 1, false⟩,
   ⟨14867, 15123, 1024, 34, 5, 1, false⟩, ⟨15123, 15379, 1024, 34, 5, 1, false⟩,
   ⟨15379, 15635, 1024, 33, 5, 1, false⟩, ⟨15635, 15891, 1024, 33, 5, 1, false⟩,
   ⟨15891, 16147, 1024, 33, 5, 1, false⟩, ⟨16147, 16403, 1024, 33, 5, 1, false⟩,
   ⟨16403, 16915, 1024, 32, 7, 1, false⟩, ⟨16915, 17427, 1024, 32, 6, 1, false⟩,
   ⟨17427, 17939, 1024, 31, 6, 1, false⟩, ⟨17939, 18451, 1024, 31, 5, 1, false⟩,
   ⟨18451, 18963, 1024, 30, 5, 1, false⟩, ⟨18963, 19475, 1024, 30, 5, 1, false⟩,
   ⟨19475, 19987, 1024, 29, 5, 1, false⟩, ⟨19987, 20499, 1024, 29, 5, 1, false⟩,
   ⟨20499, 21011, 1024, 28, 5, 1, false⟩, ⟨21011, 21523, 1024, 28, 5, 1, false⟩,
   ⟨21523, 22035, 1024, 27, 5, 1, false⟩, ⟨22035, 22547, 1024, 27, 5, 1, false⟩,
   ⟨22547, 23059, 1024, 26, 5, 1, false⟩, ⟨23059, 23571, 1024, 26, 5, 1, false⟩,
   ⟨23571, 24083, 1024, 25, 4, 1, false⟩, ⟨24083, 24595, 1024, 25, 4, 1, false⟩,
   ⟨24595, 25107, 1024, 24, 4, 1, false⟩, ⟨25107, 25619, 1024, 24, 6, 0, false⟩,
   ⟨25619, 26131, 1024, 23, 5, 0, false⟩, ⟨26131, 26643, 1024, 23, 5, 0, false⟩,
   ⟨26643, 27667, 1024, 22, 7, 1, false⟩, ⟨27667, 28691, 1024, 21, 6, 1, false⟩,
   ⟨28691, 29715, 1024, 20, 5, 1, false⟩, ⟨29715, 30739, 1024, 19, 5, 1, false⟩,
   ⟨30739, 31763, 1024, 18, 7, 0, false⟩, ⟨31763, 32787, 1024, 17, 5, 0, false⟩,
   ⟨32787, 33811, 1024, 16, 5, 0, false⟩, ⟨33811, 34835, 1024, 15, 5, 0, false⟩,
   ⟨34835, 35859, 1024, 14, 5, 0, false⟩, ⟨35859, 36883, 1024, 13, 5, 0, false⟩,
   ⟨36883, 37907, 1024, 12, 5, 0, false⟩, ⟨37907, 38931, 1024, 11, 5, 0, false⟩,
   ⟨38931, 39955, 1024, 10, 5, 0, false⟩, ⟨39955, 40979, 1024, 9, 4, 0, false⟩,
   ⟨40979, 42003, 1024, 8, 4, 0, false⟩, ⟨42003, 43027, 1024, 7, 4, 0, false⟩,
   ⟨43027, 44051, 1024, 6, 4, 0, false⟩, ⟨44051, 45075, 1024, 5, 4, 0, false⟩,
   ⟨45075, 47123, 1024, 4, 4, 1, false⟩, ⟨47123, 49152, 1024, 2, 2, 1, false⟩]
def pcp029_od2_s1_boxes : List OddFastBox :=
  pcp029_od2_s1_boxes_c0 ++ pcp029_od2_s1_boxes_c1 ++ pcp029_od2_s1_boxes_c2
private theorem pcp029_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 2 48 1 49152 1024
      7155 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 2 48 1 49152 1024
      5565 1024 (pcp029_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_59 <|
  hr
private theorem pcp029_od2_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 2 48 1 49152 1024
      14355 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 2 48 1 49152 1024
      7155 1024 (pcp029_od2_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_119 <|
  hr
private theorem pcp029_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 2 48 1 49152 1024
      14355 1024 pcp029_od2_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp029_od2_s1_167 <|
  checkOddSegFast_nil (by decide)
theorem pcp029_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp029_pPos pcp029_pNeg pcp029_pPosCol pcp029_pNegCol
      2060 2068 5465 5490 4000 2 48 1 49152 1024
      5565 1024 pcp029_od2_s1_boxes = true :=
  pcp029_od2_s1_ok_s0 <|
  pcp029_od2_s1_ok_s1 <|
  pcp029_od2_s1_ok_last

theorem pcp029_od2_s1 :
    OnRect 2060 2068 5465 5490 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp029_alpha 48 1 2
        5565 1024 49152 1024) :=
  pcp029_oddSeg 2 5565 1024 (by decide) 49152 1024 (by decide)
    pcp029_od2_s1_boxes rfl pcp029_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
