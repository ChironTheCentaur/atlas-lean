/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP103Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[219/160,1101/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp103_od2_s0_0 :
    pcp103_odBoxOk 2
      ⟨24, 25, 8, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_1 :
    pcp103_odBoxOk 2
      ⟨50, 51, 16, 45, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_2 :
    pcp103_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_3 :
    pcp103_odBoxOk 2
      ⟨52, 53, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_4 :
    pcp103_odBoxOk 2
      ⟨53, 54, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_5 :
    pcp103_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_6 :
    pcp103_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_7 :
    pcp103_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_8 :
    pcp103_odBoxOk 2
      ⟨222, 223, 64, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_9 :
    pcp103_odBoxOk 2
      ⟨223, 224, 64, 45, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_10 :
    pcp103_odBoxOk 2
      ⟨896, 897, 256, 51, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s0_11 :
    pcp103_odBoxOk 2
      ⟨3588, 3589, 1024, 51, 17, 2, false⟩ = true := by
  decide +kernel
def pcp103_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 13, 1, true⟩, ⟨50, 51, 16, 45, 10, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 11, 1, true⟩, ⟨53, 54, 16, 45, 12, 1, true⟩, ⟨108, 109, 32, 45, 11, 1, true⟩,
   ⟨109, 110, 32, 45, 12, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨222, 223, 64, 45, 13, 1, true⟩, ⟨223, 224, 64, 45, 15, 1, true⟩,
   ⟨896, 897, 256, 51, 17, 1, false⟩, ⟨3588, 3589, 1024, 51, 17, 2, false⟩]
theorem pcp103_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 2 48 1 3589 1024 24 8 pcp103_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s0_11 <|
  checkOddSegFast_nil (by decide)

theorem pcp103_od2_s0 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 2
        24 8 3589 1024) :=
  pcp103_oddSeg 2 24 8 (by decide) 3589 1024 (by decide)
    pcp103_od2_s0_boxes rfl pcp103_od2_s0_ok

theorem pcp103_od2_s1_0 :
    pcp103_odBoxOk 2
      ⟨4917, 4919, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_1 :
    pcp103_odBoxOk 2
      ⟨4919, 4923, 1024, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_2 :
    pcp103_odBoxOk 2
      ⟨4923, 4931, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_3 :
    pcp103_odBoxOk 2
      ⟨4931, 4947, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_4 :
    pcp103_odBoxOk 2
      ⟨4947, 4963, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_5 :
    pcp103_odBoxOk 2
      ⟨4963, 4979, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_6 :
    pcp103_odBoxOk 2
      ⟨4979, 5011, 1024, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_7 :
    pcp103_odBoxOk 2
      ⟨5011, 5043, 1024, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_8 :
    pcp103_odBoxOk 2
      ⟨5043, 5075, 1024, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_9 :
    pcp103_odBoxOk 2
      ⟨5075, 5107, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_10 :
    pcp103_odBoxOk 2
      ⟨5107, 5139, 1024, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_11 :
    pcp103_odBoxOk 2
      ⟨5139, 5171, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_12 :
    pcp103_odBoxOk 2
      ⟨5171, 5203, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_13 :
    pcp103_odBoxOk 2
      ⟨5203, 5235, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_14 :
    pcp103_odBoxOk 2
      ⟨5235, 5267, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_15 :
    pcp103_odBoxOk 2
      ⟨5267, 5331, 1024, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_16 :
    pcp103_odBoxOk 2
      ⟨5331, 5395, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_17 :
    pcp103_odBoxOk 2
      ⟨5395, 5459, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_18 :
    pcp103_odBoxOk 2
      ⟨5459, 5523, 1024, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_19 :
    pcp103_odBoxOk 2
      ⟨5523, 5587, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_20 :
    pcp103_odBoxOk 2
      ⟨5587, 5651, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_21 :
    pcp103_odBoxOk 2
      ⟨5651, 5715, 1024, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_22 :
    pcp103_odBoxOk 2
      ⟨5715, 5779, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_23 :
    pcp103_odBoxOk 2
      ⟨5779, 5843, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_24 :
    pcp103_odBoxOk 2
      ⟨5843, 5907, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_25 :
    pcp103_odBoxOk 2
      ⟨5907, 5971, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_26 :
    pcp103_odBoxOk 2
      ⟨5971, 6035, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_27 :
    pcp103_odBoxOk 2
      ⟨6035, 6099, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_28 :
    pcp103_odBoxOk 2
      ⟨6099, 6163, 1024, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_29 :
    pcp103_odBoxOk 2
      ⟨6163, 6227, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_30 :
    pcp103_odBoxOk 2
      ⟨6227, 6291, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_31 :
    pcp103_odBoxOk 2
      ⟨6291, 6355, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_32 :
    pcp103_odBoxOk 2
      ⟨6355, 6419, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_33 :
    pcp103_odBoxOk 2
      ⟨6419, 6547, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_34 :
    pcp103_odBoxOk 2
      ⟨6547, 6675, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_35 :
    pcp103_odBoxOk 2
      ⟨6675, 6803, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_36 :
    pcp103_odBoxOk 2
      ⟨6803, 6931, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_37 :
    pcp103_odBoxOk 2
      ⟨6931, 7059, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_38 :
    pcp103_odBoxOk 2
      ⟨7059, 7187, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_39 :
    pcp103_odBoxOk 2
      ⟨7187, 7315, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_40 :
    pcp103_odBoxOk 2
      ⟨7315, 7443, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_41 :
    pcp103_odBoxOk 2
      ⟨7443, 7571, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_42 :
    pcp103_odBoxOk 2
      ⟨7571, 7699, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_43 :
    pcp103_odBoxOk 2
      ⟨7699, 7827, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_44 :
    pcp103_odBoxOk 2
      ⟨7827, 7955, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_45 :
    pcp103_odBoxOk 2
      ⟨7955, 8083, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_46 :
    pcp103_odBoxOk 2
      ⟨8083, 8211, 1024, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_47 :
    pcp103_odBoxOk 2
      ⟨8211, 8339, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_48 :
    pcp103_odBoxOk 2
      ⟨8339, 8467, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_49 :
    pcp103_odBoxOk 2
      ⟨8467, 8595, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_50 :
    pcp103_odBoxOk 2
      ⟨8595, 8723, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_51 :
    pcp103_odBoxOk 2
      ⟨8723, 8851, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_52 :
    pcp103_odBoxOk 2
      ⟨8851, 8979, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_53 :
    pcp103_odBoxOk 2
      ⟨8979, 9107, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_54 :
    pcp103_odBoxOk 2
      ⟨9107, 9235, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_55 :
    pcp103_odBoxOk 2
      ⟨9235, 9363, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_56 :
    pcp103_odBoxOk 2
      ⟨9363, 9491, 1024, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_57 :
    pcp103_odBoxOk 2
      ⟨9491, 9747, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_58 :
    pcp103_odBoxOk 2
      ⟨9747, 10003, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_59 :
    pcp103_odBoxOk 2
      ⟨10003, 10259, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_60 :
    pcp103_odBoxOk 2
      ⟨10259, 10515, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_61 :
    pcp103_odBoxOk 2
      ⟨10515, 10771, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_62 :
    pcp103_odBoxOk 2
      ⟨10771, 11027, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_63 :
    pcp103_odBoxOk 2
      ⟨11027, 11283, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_64 :
    pcp103_odBoxOk 2
      ⟨11283, 11539, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_65 :
    pcp103_odBoxOk 2
      ⟨11539, 11795, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_66 :
    pcp103_odBoxOk 2
      ⟨11795, 12051, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_67 :
    pcp103_odBoxOk 2
      ⟨12051, 12307, 1024, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_68 :
    pcp103_odBoxOk 2
      ⟨12307, 12563, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_69 :
    pcp103_odBoxOk 2
      ⟨12563, 12819, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_70 :
    pcp103_odBoxOk 2
      ⟨12819, 13075, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_71 :
    pcp103_odBoxOk 2
      ⟨13075, 13331, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_72 :
    pcp103_odBoxOk 2
      ⟨13331, 13587, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_73 :
    pcp103_odBoxOk 2
      ⟨13587, 13843, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_74 :
    pcp103_odBoxOk 2
      ⟨13843, 14355, 1024, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_75 :
    pcp103_odBoxOk 2
      ⟨14355, 14867, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_76 :
    pcp103_odBoxOk 2
      ⟨14867, 15379, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_77 :
    pcp103_odBoxOk 2
      ⟨15379, 15891, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_78 :
    pcp103_odBoxOk 2
      ⟨15891, 16403, 1024, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_79 :
    pcp103_odBoxOk 2
      ⟨16403, 16915, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_80 :
    pcp103_odBoxOk 2
      ⟨16915, 17427, 1024, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_81 :
    pcp103_odBoxOk 2
      ⟨17427, 17939, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_82 :
    pcp103_odBoxOk 2
      ⟨17939, 18451, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_83 :
    pcp103_odBoxOk 2
      ⟨18451, 18963, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_84 :
    pcp103_odBoxOk 2
      ⟨18963, 19475, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_85 :
    pcp103_odBoxOk 2
      ⟨19475, 19987, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_86 :
    pcp103_odBoxOk 2
      ⟨19987, 20499, 1024, 29, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_87 :
    pcp103_odBoxOk 2
      ⟨20499, 21011, 1024, 28, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_88 :
    pcp103_odBoxOk 2
      ⟨21011, 22035, 1024, 28, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_89 :
    pcp103_odBoxOk 2
      ⟨22035, 23059, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_90 :
    pcp103_odBoxOk 2
      ⟨23059, 24083, 1024, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_91 :
    pcp103_odBoxOk 2
      ⟨24083, 25107, 1024, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_92 :
    pcp103_odBoxOk 2
      ⟨25107, 26131, 1024, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_93 :
    pcp103_odBoxOk 2
      ⟨26131, 27155, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_94 :
    pcp103_odBoxOk 2
      ⟨27155, 28179, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_95 :
    pcp103_odBoxOk 2
      ⟨28179, 29203, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_96 :
    pcp103_odBoxOk 2
      ⟨29203, 30227, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_97 :
    pcp103_odBoxOk 2
      ⟨30227, 31251, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_98 :
    pcp103_odBoxOk 2
      ⟨31251, 32275, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_99 :
    pcp103_odBoxOk 2
      ⟨32275, 33299, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_100 :
    pcp103_odBoxOk 2
      ⟨33299, 34323, 1024, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_101 :
    pcp103_odBoxOk 2
      ⟨34323, 35347, 1024, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_102 :
    pcp103_odBoxOk 2
      ⟨35347, 37395, 1024, 14, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_103 :
    pcp103_odBoxOk 2
      ⟨37395, 39443, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_104 :
    pcp103_odBoxOk 2
      ⟨39443, 41491, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_105 :
    pcp103_odBoxOk 2
      ⟨41491, 43539, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_106 :
    pcp103_odBoxOk 2
      ⟨43539, 45587, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_107 :
    pcp103_odBoxOk 2
      ⟨91174, 94739, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp103_od2_s1_108 :
    pcp103_odBoxOk 2
      ⟨94739, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp103_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨4917, 4919, 1024, 50, 14, 1, false⟩, ⟨4919, 4923, 1024, 50, 14, 1, false⟩,
   ⟨4923, 4931, 1024, 44, 14, 1, false⟩, ⟨4931, 4947, 1024, 44, 14, 1, false⟩,
   ⟨4947, 4963, 1024, 44, 13, 1, false⟩, ⟨4963, 4979, 1024, 44, 13, 1, false⟩,
   ⟨4979, 5011, 1024, 44, 14, 1, false⟩, ⟨5011, 5043, 1024, 44, 13, 1, false⟩,
   ⟨5043, 5075, 1024, 44, 12, 1, false⟩, ⟨5075, 5107, 1024, 44, 11, 1, false⟩,
   ⟨5107, 5139, 1024, 44, 11, 1, false⟩, ⟨5139, 5171, 1024, 43, 11, 1, false⟩,
   ⟨5171, 5203, 1024, 43, 11, 1, false⟩, ⟨5203, 5235, 1024, 43, 11, 1, false⟩,
   ⟨5235, 5267, 1024, 43, 11, 1, false⟩, ⟨5267, 5331, 1024, 43, 13, 1, false⟩,
   ⟨5331, 5395, 1024, 43, 11, 1, false⟩, ⟨5395, 5459, 1024, 43, 11, 1, false⟩,
   ⟨5459, 5523, 1024, 43, 11, 1, false⟩, ⟨5523, 5587, 1024, 43, 10, 1, false⟩,
   ⟨5587, 5651, 1024, 43, 10, 1, false⟩, ⟨5651, 5715, 1024, 43, 10, 1, false⟩,
   ⟨5715, 5779, 1024, 43, 9, 1, false⟩, ⟨5779, 5843, 1024, 43, 9, 1, false⟩,
   ⟨5843, 5907, 1024, 43, 9, 1, false⟩, ⟨5907, 5971, 1024, 43, 9, 1, false⟩,
   ⟨5971, 6035, 1024, 43, 9, 1, false⟩, ⟨6035, 6099, 1024, 43, 9, 1, false⟩,
   ⟨6099, 6163, 1024, 43, 9, 1, false⟩, ⟨6163, 6227, 1024, 42, 9, 1, false⟩,
   ⟨6227, 6291, 1024, 42, 9, 1, false⟩, ⟨6291, 6355, 1024, 42, 9, 1, false⟩,
   ⟨6355, 6419, 1024, 42, 8, 1, false⟩, ⟨6419, 6547, 1024, 42, 11, 1, false⟩,
   ⟨6547, 6675, 1024, 42, 10, 1, false⟩, ⟨6675, 6803, 1024, 42, 9, 1, false⟩,
   ⟨6803, 6931, 1024, 42, 9, 1, false⟩, ⟨6931, 7059, 1024, 42, 9, 1, false⟩,
   ⟨7059, 7187, 1024, 42, 9, 1, false⟩, ⟨7187, 7315, 1024, 41, 9, 1, false⟩,
   ⟨7315, 7443, 1024, 41, 8, 1, false⟩, ⟨7443, 7571, 1024, 41, 8, 1, false⟩,
   ⟨7571, 7699, 1024, 41, 8, 1, false⟩, ⟨7699, 7827, 1024, 41, 7, 1, false⟩,
   ⟨7827, 7955, 1024, 41, 7, 1, false⟩, ⟨7955, 8083, 1024, 41, 7, 1, false⟩,
   ⟨8083, 8211, 1024, 41, 7, 1, false⟩, ⟨8211, 8339, 1024, 40, 7, 1, false⟩,
   ⟨8339, 8467, 1024, 40, 7, 1, false⟩, ⟨8467, 8595, 1024, 40, 7, 1, false⟩,
   ⟨8595, 8723, 1024, 40, 7, 1, false⟩, ⟨8723, 8851, 1024, 40, 7, 1, false⟩,
   ⟨8851, 8979, 1024, 40, 7, 1, false⟩, ⟨8979, 9107, 1024, 40, 7, 1, false⟩,
   ⟨9107, 9235, 1024, 40, 7, 1, false⟩, ⟨9235, 9363, 1024, 39, 6, 1, false⟩,
   ⟨9363, 9491, 1024, 39, 6, 1, false⟩, ⟨9491, 9747, 1024, 39, 9, 1, false⟩,
   ⟨9747, 10003, 1024, 39, 8, 1, false⟩, ⟨10003, 10259, 1024, 39, 7, 1, false⟩]
def pcp103_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨10259, 10515, 1024, 38, 7, 1, false⟩, ⟨10515, 10771, 1024, 38, 7, 1, false⟩,
   ⟨10771, 11027, 1024, 38, 7, 1, false⟩, ⟨11027, 11283, 1024, 38, 6, 1, false⟩,
   ⟨11283, 11539, 1024, 37, 6, 1, false⟩, ⟨11539, 11795, 1024, 37, 6, 1, false⟩,
   ⟨11795, 12051, 1024, 37, 5, 1, false⟩, ⟨12051, 12307, 1024, 37, 5, 1, false⟩,
   ⟨12307, 12563, 1024, 36, 5, 1, false⟩, ⟨12563, 12819, 1024, 36, 5, 1, false⟩,
   ⟨12819, 13075, 1024, 36, 5, 1, false⟩, ⟨13075, 13331, 1024, 36, 5, 1, false⟩,
   ⟨13331, 13587, 1024, 35, 5, 1, false⟩, ⟨13587, 13843, 1024, 35, 5, 1, false⟩,
   ⟨13843, 14355, 1024, 35, 8, 1, false⟩, ⟨14355, 14867, 1024, 34, 7, 1, false⟩,
   ⟨14867, 15379, 1024, 34, 6, 1, false⟩, ⟨15379, 15891, 1024, 33, 6, 1, false⟩,
   ⟨15891, 16403, 1024, 33, 5, 1, false⟩, ⟨16403, 16915, 1024, 32, 5, 1, false⟩,
   ⟨16915, 17427, 1024, 32, 5, 1, false⟩, ⟨17427, 17939, 1024, 31, 5, 1, false⟩,
   ⟨17939, 18451, 1024, 31, 5, 1, false⟩, ⟨18451, 18963, 1024, 30, 5, 1, false⟩,
   ⟨18963, 19475, 1024, 30, 5, 1, false⟩, ⟨19475, 19987, 1024, 29, 5, 1, false⟩,
   ⟨19987, 20499, 1024, 29, 4, 1, false⟩, ⟨20499, 21011, 1024, 28, 4, 1, false⟩,
   ⟨21011, 22035, 1024, 28, 7, 1, false⟩, ⟨22035, 23059, 1024, 27, 6, 1, false⟩,
   ⟨23059, 24083, 1024, 26, 5, 1, false⟩, ⟨24083, 25107, 1024, 25, 5, 1, false⟩,
   ⟨25107, 26131, 1024, 24, 8, 0, false⟩, ⟨26131, 27155, 1024, 23, 6, 0, false⟩,
   ⟨27155, 28179, 1024, 22, 5, 0, false⟩, ⟨28179, 29203, 1024, 21, 5, 0, false⟩,
   ⟨29203, 30227, 1024, 20, 5, 0, false⟩, ⟨30227, 31251, 1024, 19, 5, 0, false⟩,
   ⟨31251, 32275, 1024, 18, 4, 0, false⟩, ⟨32275, 33299, 1024, 17, 4, 0, false⟩,
   ⟨33299, 34323, 1024, 16, 4, 0, false⟩, ⟨34323, 35347, 1024, 15, 4, 0, false⟩,
   ⟨35347, 37395, 1024, 14, 6, 1, false⟩, ⟨37395, 39443, 1024, 12, 6, 0, false⟩,
   ⟨39443, 41491, 1024, 10, 5, 0, false⟩, ⟨41491, 43539, 1024, 8, 5, 0, false⟩,
   ⟨43539, 45587, 1024, 6, 5, 0, false⟩, ⟨91174, 94739, 2048, 4, 4, 0, false⟩,
   ⟨94739, 98304, 2048, 2, 2, 0, false⟩]
def pcp103_od2_s1_boxes : List OddFastBox :=
  pcp103_od2_s1_boxes_c0 ++ pcp103_od2_s1_boxes_c1
private theorem pcp103_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 2 48 1 98304 2048
      10259 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 2 48 1 98304 2048
      4917 1024 (pcp103_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_59 <|
  hr
private theorem pcp103_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 2 48 1 98304 2048
      10259 1024 pcp103_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp103_od2_s1_108 <|
  checkOddSegFast_nil (by decide)
theorem pcp103_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp103_pPos pcp103_pNeg pcp103_pPosCol pcp103_pNegCol
      2048 2054 5475 5505 4000 2 48 1 98304 2048
      4917 1024 pcp103_od2_s1_boxes = true :=
  pcp103_od2_s1_ok_s0 <|
  pcp103_od2_s1_ok_last

theorem pcp103_od2_s1 :
    OnRect 2048 2054 5475 5505 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp103_alpha 48 1 2
        4917 1024 98304 2048) :=
  pcp103_oddSeg 2 4917 1024 (by decide) 98304 2048 (by decide)
    pcp103_od2_s1_boxes rfl pcp103_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
